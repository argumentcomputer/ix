/-
  Ix.Frontend.Elab.CircuitEntryV2: Pure First-Order `IxCCAiur.Mutable`-Compilable
  Entrypoint over `VerifyElabV2` (`ElabClaimV2` `E8 0B 00 07 03`, Tier-1 `Prop`-Only
  Statement Certification, Pollack Defenses 1–5, Safe `set_option` Allowlist, Lean 4.37
  Module Visibility, Surface Parser, `MetaCore` v2, Cycle-Free Proof-Producing `SimpV2`,
  Pure `MetaIr` Step Interpreter, and Paired `ClaimV1` Linkage).

  Circuit Hygiene Guarantees:
  - Imports ONLY `Ix.Address.Pure` (real RFC 7693 `BLAKE2b-512` `B2M16`, zero stubs).
  - ZERO raw string literals (`Lit.str`), ZERO `Std.HashMap`, ZERO `partial`, ZERO `unsafe`,
    ZERO `panic!` / `!` indexing, ZERO `WellFounded.fix`, ZERO `sorry`/`admit`/`native_decide`.
  - Every function is total and structurally recursive on `Nat` fuel, `List`, or a small ADT.
  - Formal propositional equivalences to `Ix.Frontend.VerifyElabV2`, `ImportManifestV2`,
    `Sym.validateUtf8SourceSafe`, `Ix.ClaimV1`, and `Ix.Cert.Frontend.V2.VerifyElabV2Sound`
    are proved in `Ix/Frontend/Elab/CircuitEntryV2Proof.lean`.
-/
module

public import Ix.Address.Pure

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.CircuitEntryV2

/-! ## Section 1: Safe Byte-Stream & `B2M16` Digest Primitives (Zero `Lit.str`, Zero `panic!`) -/

/-- Total bounds-checked byte read from witness `Array Nat` (`0` if OOB). -/
@[inline] def arrGetNat (arr : Array Nat) (i : Nat) : Nat :=
  if h : i < arr.size then arr[i] else 0

/-- Total bounds-checked byte read from `ByteArray` as `Nat` (`0` if OOB). -/
@[inline] def baGetNat (ba : ByteArray) (i : Nat) : Nat :=
  if h : i < ba.size then (ba.data[i]'h).toNat else 0

/-- Extract `len` bytes starting at `start` from `Array Nat` into a `ByteArray`. -/
def sliceToByteArrayAux (arr : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | r + 1, idx, acc =>
    sliceToByteArrayAux arr r (idx + 1) (acc.push (UInt8.ofNat (arrGetNat arr idx)))

def sliceToByteArray (arr : Array Nat) (start len : Nat) : ByteArray :=
  sliceToByteArrayAux arr len start ByteArray.empty

/-- Convert a `List Nat` of bytes into a `ByteArray`. -/
def listNatToByteArrayAux : List Nat → ByteArray → ByteArray
  | [], acc => acc
  | b :: rest, acc => listNatToByteArrayAux rest (acc.push (UInt8.ofNat b))

def listNatToByteArray (bs : List Nat) : ByteArray :=
  listNatToByteArrayAux bs ByteArray.empty

/-- Convert a `ByteArray` into `List Nat` of byte values `0..255`. -/
def byteArrayToListNatAux (ba : ByteArray) : Nat → Nat → List Nat → List Nat
  | 0, _, rev => rev.reverse
  | r + 1, i, rev => byteArrayToListNatAux ba r (i + 1) (baGetNat ba i :: rev)

def byteArrayToListNat (ba : ByteArray) : List Nat :=
  byteArrayToListNatAux ba ba.size 0 []

/-- Append `ByteArray` `b` onto `a` without calling `panic!`. -/
def baAppendAux (b : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | r + 1, i, acc => baAppendAux b r (i + 1) (acc.push (UInt8.ofNat (baGetNat b i)))

def baAppend (a b : ByteArray) : ByteArray :=
  baAppendAux b b.size 0 a

/-- Push a little-endian `u64` (`8` bytes) onto a `ByteArray`. -/
def pushU64LEBytes (bs : ByteArray) (n : Nat) : ByteArray :=
  let b0 := bs.push (UInt8.ofNat (n % 256))
  let b1 := b0.push (UInt8.ofNat ((n / 256) % 256))
  let b2 := b1.push (UInt8.ofNat ((n / 65536) % 256))
  let b3 := b2.push (UInt8.ofNat ((n / 16777216) % 256))
  let b4 := b3.push (UInt8.ofNat ((n / 4294967296) % 256))
  let b5 := b4.push (UInt8.ofNat ((n / 1099511627776) % 256))
  let b6 := b5.push (UInt8.ofNat ((n / 281474976710656) % 256))
  b6.push (UInt8.ofNat ((n / 72057594037927936) % 256))

/-- Push a little-endian `u32` (`4` bytes) onto a `ByteArray`. -/
def pushU32LEBytes (bs : ByteArray) (n : Nat) : ByteArray :=
  let b0 := bs.push (UInt8.ofNat (n % 256))
  let b1 := b0.push (UInt8.ofNat ((n / 256) % 256))
  let b2 := b1.push (UInt8.ofNat ((n / 65536) % 256))
  b2.push (UInt8.ofNat ((n / 16777216) % 256))

/-- Push a `u64_le` length-prefixed byte payload onto `bs` (matches `ImportManifest.pushLenBytes`). -/
def pushLenBytesLE (bs payload : ByteArray) : ByteArray :=
  baAppend (pushU64LEBytes bs payload.size) payload

/-- Compute domain-separated `64 B` `B2M16` digest matching `ImportManifest.hashDomain`. -/
def hashDomainBytes (domBytes : List Nat) (payload : ByteArray) : ByteArray :=
  let domBa := listNatToByteArray domBytes
  (AddressV1.b2m16Pure (baAppend (pushLenBytesLE ByteArray.empty domBa) payload)).hash

/-- Constant-width `ByteArray` equality (checks size and every byte). -/
def baEqAux (a b : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i => Nat.beq (baGetNat a i) (baGetNat b i) && baEqAux a b r (i + 1)

def baEq (a b : ByteArray) : Bool :=
  Nat.beq a.size b.size && baEqAux a b a.size 0

/-- True iff all 64 bytes of `a` are zero. -/
def isZeroAddr64Aux (a : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i => Nat.beq (baGetNat a i) 0 && isZeroAddr64Aux a r (i + 1)

def isZeroAddr64 (a : ByteArray) : Bool :=
  Nat.beq a.size 64 && isZeroAddr64Aux a 64 0

/-- Read the `i`-th little-endian `u32` word (`0 ≤ i < 16`) from a 64-byte digest. -/
def readWord32LE (ba : ByteArray) (wordIdx : Nat) : Nat :=
  let base := 4 * wordIdx
  baGetNat ba base +
  baGetNat ba (base + 1) * 256 +
  baGetNat ba (base + 2) * 65536 +
  baGetNat ba (base + 3) * 16777216

/-- Compare a 64-byte `B2M16` digest against 16 public little-endian `u32` words. -/
def digestMatchesWords16 (digest : ByteArray)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Bool :=
  Nat.beq digest.size 64 &&
  Nat.beq (readWord32LE digest 0) d0 &&
  Nat.beq (readWord32LE digest 1) d1 &&
  Nat.beq (readWord32LE digest 2) d2 &&
  Nat.beq (readWord32LE digest 3) d3 &&
  Nat.beq (readWord32LE digest 4) d4 &&
  Nat.beq (readWord32LE digest 5) d5 &&
  Nat.beq (readWord32LE digest 6) d6 &&
  Nat.beq (readWord32LE digest 7) d7 &&
  Nat.beq (readWord32LE digest 8) d8 &&
  Nat.beq (readWord32LE digest 9) d9 &&
  Nat.beq (readWord32LE digest 10) d10 &&
  Nat.beq (readWord32LE digest 11) d11 &&
  Nat.beq (readWord32LE digest 12) d12 &&
  Nat.beq (readWord32LE digest 13) d13 &&
  Nat.beq (readWord32LE digest 14) d14 &&
  Nat.beq (readWord32LE digest 15) d15

/-- Pure structural byte-list equality, prefix, substring, and lexicographical compare. -/
def bytesEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && bytesEq xs ys
  | _, _ => false

def bytesHasPrefix : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => Nat.beq x y && bytesHasPrefix xs ys

def bytesHasSubstr : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | xs@(_ :: tail), needle => bytesHasPrefix xs needle || bytesHasSubstr tail needle

def bytesCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if Nat.blt x y then .lt
    else if Nat.blt y x then .gt
    else bytesCmp xs ys

/-- Byte-by-byte lexicographical comparison on `ByteArray` (matches `Address.cmpBytes`). -/
def baCmpAux (a b : ByteArray) : Nat → Nat → Ordering
  | 0, _ =>
    if Nat.blt a.size b.size then .lt
    else if Nat.blt b.size a.size then .gt
    else .eq
  | r + 1, i =>
    let xa := baGetNat a i
    let xb := baGetNat b i
    if Nat.blt xa xb then .lt
    else if Nat.blt xb xa then .gt
    else baCmpAux a b r (i + 1)

def baCmp (a b : ByteArray) : Ordering :=
  baCmpAux a b (if Nat.blt a.size b.size then a.size else b.size) 0

/-- 16-byte personalization `"ix/mrk/leaf/v1\x00\x00"` (exact mirror of `DomainTag.ixMrkLeaf`). -/
def bMrkLeafPersonal : List Nat :=
  [105, 120, 47, 109, 114, 107, 47, 108, 101, 97, 102, 47, 118, 49, 0, 0]

/-- 16-byte personalization `"ix/mrk/node/v1\x00\x00"` (exact mirror of `DomainTag.ixMrkNode`). -/
def bMrkNodePersonal : List Nat :=
  [105, 120, 47, 109, 114, 107, 47, 110, 111, 100, 101, 47, 118, 49, 0, 0]

/-- 64-byte zero sentinel for canonical `MerkleV1` odd-level padding. -/
def zeroAddr64Core : ByteArray :=
  ByteArray.mk (Array.replicate 64 (0 : UInt8))

/-- Exact `Ix.Merkle.leafHashV1` (`BLAKE2b-512` with `ix/mrk/leaf/v1\0\0`). -/
def merkleLeafHashV1Core (addr : ByteArray) : ByteArray :=
  (Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
    (listNatToByteArray bMrkLeafPersonal) addr).toBytes

/-- Exact `Ix.Merkle.nodeHashV1` (`BLAKE2b-512` with `ix/mrk/node/v1\0\0`). -/
def merkleNodeHashV1Core (left right : ByteArray) : ByteArray :=
  (Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
    (listNatToByteArray bMrkNodePersonal) (baAppend left right)).toBytes

/-- Insert `x` into a strictly ascending deduplicated list of `ByteArray`s. -/
def insertSortedDedupBa (x : ByteArray) : List ByteArray → List ByteArray
  | [] => [x]
  | y :: rest =>
    match baCmp x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: insertSortedDedupBa x rest

def sortDedupBaListAux : List ByteArray → List ByteArray → List ByteArray
  | [], acc => acc
  | x :: rest, acc => sortDedupBaListAux rest (insertSortedDedupBa x acc)

def merkleReduceLevelV1Core : List ByteArray → List ByteArray
  | [] => []
  | [x] => [merkleNodeHashV1Core x zeroAddr64Core]
  | x :: y :: rest => merkleNodeHashV1Core x y :: merkleReduceLevelV1Core rest

def merkleBuildTreeV1Aux : Nat → List ByteArray → Option ByteArray
  | _, [] => none
  | _, [root] => some root
  | 0, _ => none
  | f + 1, lvl => merkleBuildTreeV1Aux f (merkleReduceLevelV1Core lvl)

/-- Canonical `Ix 1.0` `MerkleV1` root over 64-byte `AddressV1` leaves
    (matches `Ix.Merkle.merkleRootCanonicalV1` bit-for-bit!). -/
def merkleRootCanonicalV1Core (leaves : List ByteArray) : Option ByteArray :=
  let sorted := sortDedupBaListAux leaves []
  match sorted with
  | [] => none
  | [x] => some (merkleLeafHashV1Core x)
  | _ => merkleBuildTreeV1Aux 64 (sorted.map merkleLeafHashV1Core)

/-! ## Section 2: Pollack Defense 2 — Strict RFC 3629 UTF-8 + Bidi/Invisible/Control Ban -/

/-- Banned bidi, invisible format, and non-whitespace ASCII control code points
    (100% exact mirror of `Ix.Frontend.Sym.isBannedBidiOrControlCp`). -/
def isBannedSourceCodepoint (cp : Nat) : Bool :=
  Nat.blt cp 9 || Nat.beq cp 11 || Nat.beq cp 12 ||
  (Nat.ble 14 cp && Nat.ble cp 31) || Nat.beq cp 127 ||
  (Nat.ble 0x0080 cp && Nat.ble cp 0x009F) || Nat.beq cp 0x00AD ||
  Nat.beq cp 0x034F || Nat.beq cp 0x061C ||
  Nat.beq cp 0x115F || Nat.beq cp 0x1160 ||
  Nat.beq cp 0x17B4 || Nat.beq cp 0x17B5 ||
  Nat.beq cp 0x180E || Nat.beq cp 0x3164 || Nat.beq cp 0xFFA0 ||
  (Nat.ble 0x200B cp && Nat.ble cp 0x200F) ||
  (Nat.ble 0x2028 cp && Nat.ble cp 0x202E) ||
  (Nat.ble 0x2060 cp && Nat.ble cp 0x206F) ||
  (Nat.ble 0xFE00 cp && Nat.ble cp 0xFE0F) ||
  Nat.beq cp 0xFEFF || (Nat.ble 0xFFF9 cp && Nat.ble cp 0xFFFB) ||
  (Nat.ble 0x1D173 cp && Nat.ble cp 0x1D17A) ||
  (Nat.ble 0xE0000 cp && Nat.ble cp 0xE007F) ||
  (Nat.ble 0xE0100 cp && Nat.ble cp 0xE01EF)

/-- Strict RFC 3629 UTF-8 validity check over `List Nat` (no overlongs, no surrogates). -/
def validateUtf8Bytes : List Nat → Bool
  | [] => true
  | b0 :: rest =>
    if Nat.blt b0 128 then validateUtf8Bytes rest
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match rest with
      | b1 :: r1 => Nat.ble 128 b1 && Nat.blt b1 192 && validateUtf8Bytes r1
      | [] => false
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match rest with
      | b1 :: b2 :: r2 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 then
          let cp := (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)
          Nat.ble 2048 cp && (Nat.blt cp 55296 || Nat.ble 57344 cp) && validateUtf8Bytes r2
        else false
      | _ => false
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 &&
           Nat.ble 128 b3 && Nat.blt b3 192 then
          let cp := (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)
          Nat.ble 65536 cp && Nat.ble cp 1114111 && validateUtf8Bytes r3
        else false
      | _ => false
    else false

/-- Strict RFC 3629 UTF-8 + Trojan-Source bidi/invisible/control ban (Pollack Defense 2). -/
def validateUtf8SourceSafeBytes : List Nat → Bool
  | [] => true
  | b0 :: rest =>
    if Nat.blt b0 128 then
      !isBannedSourceCodepoint b0 && validateUtf8SourceSafeBytes rest
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match rest with
      | b1 :: r1 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 then
          let cp := (b0 - 192) * 64 + (b1 - 128)
          !isBannedSourceCodepoint cp && validateUtf8SourceSafeBytes r1
        else false
      | [] => false
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match rest with
      | b1 :: b2 :: r2 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 then
          let cp := (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)
          Nat.ble 2048 cp && (Nat.blt cp 55296 || Nat.ble 57344 cp) &&
          !isBannedSourceCodepoint cp && validateUtf8SourceSafeBytes r2
        else false
      | _ => false
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 &&
           Nat.ble 128 b3 && Nat.blt b3 192 then
          let cp := (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128)
          Nat.ble 65536 cp && Nat.ble cp 1114111 &&
          !isBannedSourceCodepoint cp && validateUtf8SourceSafeBytes r3
        else false
      | _ => false
    else false

/-! ## Section 3: Canonical `ElabClaimV2` (`E8 0B 00 07 03`) & Paired `ClaimV1` Wire Decoders -/

/-- Decoded `ElabClaimV2` (`0xE8 0x0B 0x00 0x07 0x03`, retiring `FLAG_FULL_COMPILER = 0x10`). -/
structure ElabClaimV2Core where
  kind          : Nat               -- 0=parseOnly, 1=alphaEnv, 2=ixonEnv, 3=singleConst
  seedPrelude   : Bool
  sourceAddr    : ByteArray         -- 64 B B2M16
  outputAddr    : ByteArray         -- 64 B B2M16
  importsAddr?  : Option ByteArray  -- 64 B
  syntaxAddr?   : Option ByteArray  -- 64 B
  exportsAddr?  : Option ByteArray  -- 64 B
  proofWitness? : Option ByteArray  -- 64 B (Tier-1 Prop-only statement certification)
  moduleName    : List Nat          -- valid UTF-8 bytes
  deriving Inhabited

/-- Cursor over a `ByteArray` for total, zero-copy canonical binary decoding. -/
structure Cursor where
  buf : ByteArray
  pos : Nat

def readByte? (c : Cursor) : Option (Nat × Cursor) :=
  if Nat.blt c.pos c.buf.size then
    some (baGetNat c.buf c.pos, { c with pos := c.pos + 1 })
  else none

def readU32LE? (c : Cursor) : Option (Nat × Cursor) :=
  if Nat.ble (c.pos + 4) c.buf.size then
    let v := baGetNat c.buf c.pos +
             baGetNat c.buf (c.pos + 1) * 256 +
             baGetNat c.buf (c.pos + 2) * 65536 +
             baGetNat c.buf (c.pos + 3) * 16777216
    some (v, { c with pos := c.pos + 4 })
  else none

def readU64LE? (c : Cursor) : Option (Nat × Cursor) :=
  if Nat.ble (c.pos + 8) c.buf.size then
    let lo := baGetNat c.buf c.pos +
              baGetNat c.buf (c.pos + 1) * 256 +
              baGetNat c.buf (c.pos + 2) * 65536 +
              baGetNat c.buf (c.pos + 3) * 16777216
    let hi := baGetNat c.buf (c.pos + 4) +
              baGetNat c.buf (c.pos + 5) * 256 +
              baGetNat c.buf (c.pos + 6) * 65536 +
              baGetNat c.buf (c.pos + 7) * 16777216
    some (lo + hi * 4294967296, { c with pos := c.pos + 8 })
  else none

def readExactBytesAux (buf : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | r + 1, idx, acc => readExactBytesAux buf r (idx + 1) (acc.push (UInt8.ofNat (baGetNat buf idx)))

def readExactBytes? (c : Cursor) (len : Nat) : Option (ByteArray × Cursor) :=
  if Nat.ble (c.pos + len) c.buf.size then
    some (readExactBytesAux c.buf len c.pos ByteArray.empty, { c with pos := c.pos + len })
  else none

def readExactListAux (buf : ByteArray) : Nat → Nat → List Nat → List Nat
  | 0, _, rev => rev.reverse
  | r + 1, idx, rev => readExactListAux buf r (idx + 1) (baGetNat buf idx :: rev)

def readExactList? (c : Cursor) (len : Nat) : Option (List Nat × Cursor) :=
  if Nat.ble (c.pos + len) c.buf.size then
    some (readExactListAux c.buf len c.pos [], { c with pos := c.pos + len })
  else none

/-- Canonical LEB128 varint decoder rejecting non-canonical trailing zeros
    (matches `ImportManifestV2.decodeVarNat`). -/
def readVarNatAux : Nat → Cursor → Option (Nat × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (b, c1) =>
      if Nat.blt b 128 then some (b, c1)
      else
        match readVarNatAux f c1 with
        | none => none
        | some (hi, c2) =>
          if Nat.beq hi 0 then none
          else some ((b - 128) + 128 * hi, c2)

def readVarNat? (c : Cursor) : Option (Nat × Cursor) :=
  readVarNatAux 10 c

def readOptAddr64? (present : Bool) (c : Cursor) : Option (Option ByteArray × Cursor) :=
  if present then
    match readExactBytes? c 64 with
    | some (a, c1) => some (some a, c1)
    | none => none
  else some (none, c)

/-- Bit-exact pure decoder for `Ix.Frontend.VerifyElabV2.ElabClaimV2` (`E8 0B 00 07 03`).
    Unconditionally rejects retired `FLAG_FULL_COMPILER` (`0x10`) and reserved bits (`0xC0`),
    invalid output kinds (`≥ 4`), invalid UTF-8 `moduleName`, or trailing bytes. -/
def decodeElabClaimV2Core? (bs : ByteArray) : Option ElabClaimV2Core :=
  let c0 : Cursor := { buf := bs, pos := 0 }
  if Nat.blt bs.size 7 then none
  else if !(Nat.beq (baGetNat bs 0) 0xE8 && Nat.beq (baGetNat bs 1) 0x0B &&
            Nat.beq (baGetNat bs 2) 0x00 && Nat.beq (baGetNat bs 3) 0x07 &&
            Nat.beq (baGetNat bs 4) 0x03) then none
  else
    let kind := baGetNat bs 5
    let flags := baGetNat bs 6
    -- `kind < 4` and `(flags &&& 0xD0) == 0` (retiring 0x10, 0x40, 0x80!)
    let bit10 := (flags / 16) % 2
    let bit40 := (flags / 64) % 2
    let bit80 := (flags / 128) % 2
    if !Nat.blt kind 4 || !Nat.beq bit10 0 || !Nat.beq bit40 0 || !Nat.beq bit80 0 then none
    else
      let seedPrelude := Nat.beq (flags % 2) 1
      let hasImports  := Nat.beq ((flags / 2) % 2) 1
      let hasSyntax   := Nat.beq ((flags / 4) % 2) 1
      let hasExports  := Nat.beq ((flags / 8) % 2) 1
      let hasWitness  := Nat.beq ((flags / 32) % 2) 1
      let c1 : Cursor := { c0 with pos := 7 }
      match readExactBytes? c1 64 with
      | none => none
      | some (sourceAddr, c2) =>
        match readExactBytes? c2 64 with
        | none => none
        | some (outputAddr, c3) =>
          match readOptAddr64? hasImports c3 with
          | none => none
          | some (importsAddr?, c4) =>
            match readOptAddr64? hasSyntax c4 with
            | none => none
            | some (syntaxAddr?, c5) =>
              match readOptAddr64? hasExports c5 with
              | none => none
              | some (exportsAddr?, c6) =>
                match readOptAddr64? hasWitness c6 with
                | none => none
                | some (proofWitness?, c7) =>
                  match readVarNat? c7 with
                  | none => none
                  | some (modLen, c8) =>
                    match readExactList? c8 modLen with
                    | none => none
                    | some (moduleName, c9) =>
                      if Nat.beq c9.pos bs.size && validateUtf8Bytes moduleName then
                        some {
                          kind, seedPrelude, sourceAddr, outputAddr
                          importsAddr?, syntaxAddr?, exportsAddr?, proofWitness?, moduleName
                        }
                      else none

/-- Exact `64 B` `B2M16` digest of `Ix.SpecDigest.specBytes` (`Committed.current`, `18,338 B`;
    note: 64-byte `B2M16(specBytes)`, distinct from 32-byte BLAKE3 `Ix.SpecDigest.specDigest`;
    cross-checked bit-exact against `Ix.SpecDigest.specBytes` via compile-time `#guard` in
    `CircuitEntryV2Proof.lean`). -/
def pinnedSpecBytesB2M16 : List Nat :=
  [49, 140, 152, 138, 188, 202, 49, 154, 111, 116, 155, 201, 7, 108, 178, 87,
   246, 8, 19, 56, 14, 93, 119, 75, 146, 15, 61, 172, 171, 171, 212, 82,
   214, 132, 123, 246, 34, 147, 6, 46, 37, 178, 215, 149, 189, 95, 114, 69,
   150, 170, 163, 147, 73, 89, 236, 93, 93, 109, 69, 39, 104, 172, 213, 39]

/-- Exact canonical wire encoding of empty `Ix.IxonV6.RoleTableV6` (`{ bound := #[], evidence := #[] }`,
    header `[0xE8, 0x0C, 0x00, 0x06, 0x00, 0x00]`; verified in `CircuitEntryV2Proof.lean`). -/
def emptyRoleTableV6Bytes : List Nat := [0xE8, 0x0C, 0x00, 0x06, 0x00, 0x00]

/-- Pinned `64 B` `B2M16` specification digest (`B2M16(Ix.SpecDigest.specBytes)`) for Mode 1
    paired `ClaimV1` envelope-binding checks. -/
def pinnedPairedSpecDigest : ByteArray :=
  listNatToByteArray pinnedSpecBytesB2M16

/-- Pinned `64 B` `B2M16` role-table binding digest (`B2M16(RoleTableV6.encode empty)`) for Mode 1
    paired `ClaimV1` envelope-binding checks. -/
def pinnedPairedBindingDigest : ByteArray :=
  (AddressV1.b2m16Pure (listNatToByteArray emptyRoleTableV6Bytes)).hash

/-- Validate an unconditional paired `ClaimV1.check` (`0xE4`) or `ClaimV1.checkEnv` (`0xE5`)
    target claim **envelope** linked to `ec`, enforcing exact `expectedSpec` and `expectedBinding`
    digests, `validator = 3` (`bindingAssumed = false`, `literalClass = false`), `axioms = none`,
    `assumptions = none`, and exact `ec.outputAddr` linkage.
    Note: Mode 1 validates the 198-byte `ClaimV1` envelope and context/root binding inside this
    circuit; full kernel STARK verification of the paired `ClaimV1.checkEnv` proof is performed
    by the outer paired verifier (pending in-circuit `ClaimV1.checkEnv` recursion). -/
def validatePairedClaimV1Core (ec : ElabClaimV2Core)
    (expectedSpec expectedBinding : ByteArray) (targetBytes : ByteArray) : Bool :=
  -- Exact unconditional `ClaimV1.{check,checkEnv}` layout = 198 bytes:
  -- [tag(0xE4|0xE5), major(0x00), minor(0x06), validator(0x03),
  --  spec(64), binding(64), optAxioms(0x00), targetAddr(64), optAssumptions(0x00)]
  if !Nat.beq targetBytes.size 198 then false
  else if !Nat.beq expectedSpec.size 64 || isZeroAddr64 expectedSpec then false
  else if !Nat.beq expectedBinding.size 64 || isZeroAddr64 expectedBinding then false
  else
    let tag := baGetNat targetBytes 0
    let maj := baGetNat targetBytes 1
    let min := baGetNat targetBytes 2
    let val := baGetNat targetBytes 3
    let optAx := baGetNat targetBytes 132
    let optAsm := baGetNat targetBytes 197
    let tagOk :=
      if Nat.beq ec.kind 2 then Nat.beq tag 0xE5       -- ixonEnv <-> checkEnv
      else if Nat.beq ec.kind 3 then Nat.beq tag 0xE4  -- singleConst <-> check
      else false
    if !tagOk || !Nat.beq maj 0x00 || !Nat.beq min 0x06 || !Nat.beq val 0x03 then false
    else if !Nat.beq optAx 0x00 || !Nat.beq optAsm 0x00 then false
    else
      let specAddr := readExactBytesAux targetBytes 64 4 ByteArray.empty
      let bindAddr := readExactBytesAux targetBytes 64 68 ByteArray.empty
      let linkedAddr := readExactBytesAux targetBytes 64 133 ByteArray.empty
      baEq specAddr expectedSpec && baEq bindAddr expectedBinding && baEq linkedAddr ec.outputAddr

/-! ## Section 4: Pure First-Order `CName`, `CLevel`, `CExpr` & Pollack Defense 5 -/

/-- First-order hierarchical Lean name with byte-list string components (zero `Lit.str`). -/
inductive CName where
  | anon
  | str (pre : CName) (seg : List Nat)
  | num (pre : CName) (idx : Nat)
  deriving Inhabited

def cNameEq : CName → CName → Bool
  | .anon, .anon => true
  | .str p1 s1, .str p2 s2 => bytesEq s1 s2 && cNameEq p1 p2
  | .num p1 n1, .num p2 n2 => Nat.beq n1 n2 && cNameEq p1 p2
  | _, _ => false

def cNameCmp : CName → CName → Ordering
  | .anon, .anon => .eq
  | .anon, _ => .lt
  | _, .anon => .gt
  | .str p1 s1, .str p2 s2 =>
    match cNameCmp p1 p2 with
    | .eq => bytesCmp s1 s2
    | o => o
  | .str .., .num .. => .lt
  | .num .., .str .. => .gt
  | .num p1 n1, .num p2 n2 =>
    match cNameCmp p1 p2 with
    | .eq =>
      if Nat.blt n1 n2 then .lt else if Nat.blt n2 n1 then .gt else .eq
    | o => o

def mkCSimple (seg : List Nat) : CName := .str .anon seg
def mkCStr2 (s1 s2 : List Nat) : CName := .str (.str .anon s1) s2

/-- Canonical `encodeNameCanonV1` matching `Ix.Frontend.ImportManifest.encodeNameCanonV1` bit-for-bit! -/
def encodeCNameCanon : CName → ByteArray
  | .anon => ByteArray.empty.push 0
  | .str pre s =>
    let b := (encodeCNameCanon pre).push 1
    pushLenBytesLE b (listNatToByteArray s)
  | .num pre n =>
    pushU64LEBytes ((encodeCNameCanon pre).push 2) n

/-- Unambiguous prefix wire encoder/decoder for `CName` (used in witness & MetaIr payloads,
    while `encodeCNameCanon` matches `ImportManifest.encodeNameCanonV1` bit-for-bit for hashing!). -/
def encodeCNameWire : CName → ByteArray
  | .anon => ByteArray.empty.push 0
  | .str pre s =>
    baAppend (pushLenBytesLE (ByteArray.empty.push 1) (listNatToByteArray s)) (encodeCNameWire pre)
  | .num pre n =>
    baAppend (pushU64LEBytes (ByteArray.empty.push 2) n) (encodeCNameWire pre)

/-- Prefix wire decoder for `CName` (inverse of `encodeCNameWire`), enforcing Pollack Defense 2
    (`validateUtf8SourceSafeBytes`) on every string segment to block bidi/invisible/control names! -/
def decodeCNameWireAux : Nat → Cursor → Option (CName × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (0, c1) => some (.anon, c1)
    | some (1, c1) =>
      match readU64LE? c1 with
      | none => none
      | some (len, c2) =>
        match readExactList? c2 len with
        | none => none
        | some (seg, c3) =>
          if !validateUtf8SourceSafeBytes seg then none
          else match decodeCNameWireAux f c3 with
          | some (pre, c4) => some (.str pre seg, c4)
          | none => none
    | some (2, c1) =>
      match readU64LE? c1 with
      | none => none
      | some (n, c2) =>
        match decodeCNameWireAux f c2 with
        | some (pre, c3) => some (.num pre n, c3)
        | none => none
    | _ => none

def encodeCNameListWireAux : List CName → ByteArray → ByteArray
  | [], acc => acc
  | n :: rest, acc => encodeCNameListWireAux rest (baAppend acc (encodeCNameWire n))

def encodeCNameListWire (ns : List CName) : ByteArray :=
  encodeCNameListWireAux ns (pushU64LEBytes ByteArray.empty ns.length)

def encodeCNameListCanonAux : List CName → ByteArray → ByteArray
  | [], acc => acc
  | n :: rest, acc => encodeCNameListCanonAux rest (baAppend acc (encodeCNameCanon n))

def encodeCNameListCanon (ns : List CName) : ByteArray :=
  encodeCNameListCanonAux ns (pushU64LEBytes ByteArray.empty ns.length)

def decodeCNameListWireAux : Nat → Cursor → List CName → Option (List CName × Cursor)
  | 0, c, rev => some (rev.reverse, c)
  | k + 1, c, rev =>
    match decodeCNameWireAux 64 c with
    | none => none
    | some (nm, c1) => decodeCNameListWireAux k c1 (nm :: rev)

/-- First-order universe level. -/
inductive CLevel where
  | zero
  | succ (u : CLevel)
  | max (a b : CLevel)
  | imax (a b : CLevel)
  | param (nm : CName)
  deriving Inhabited

def cLevelEq : CLevel → CLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => cLevelEq a b
  | .max a1 a2, .max b1 b2 => cLevelEq a1 b1 && cLevelEq a2 b2
  | .imax a1 a2, .imax b1 b2 => cLevelEq a1 b1 && cLevelEq a2 b2
  | .param n1, .param n2 => cNameEq n1 n2
  | _, _ => false

def cLevelNorm : Nat → CLevel → CLevel
  | 0, u => u
  | _ + 1, .zero => .zero
  | f + 1, .succ u => .succ (cLevelNorm f u)
  | f + 1, .max a b =>
    let a' := cLevelNorm f a
    let b' := cLevelNorm f b
    if cLevelEq a' b' then a'
    else match a', b' with
      | .zero, x => x
      | x, .zero => x
      | _, _ => .max a' b'
  | f + 1, .imax a b =>
    let b' := cLevelNorm f b
    match b' with
    | .zero => .zero
    | _ =>
      let a' := cLevelNorm f a
      if cLevelEq a' b' then a' else .imax a' b'
  | _, .param n => .param n

def encodeCLevelCanon : CLevel → ByteArray
  | .zero => ByteArray.empty.push 0
  | .succ x => baAppend (ByteArray.empty.push 1) (encodeCLevelCanon x)
  | .max x y => baAppend (baAppend (ByteArray.empty.push 2) (encodeCLevelCanon x)) (encodeCLevelCanon y)
  | .imax x y => baAppend (baAppend (ByteArray.empty.push 3) (encodeCLevelCanon x)) (encodeCLevelCanon y)
  | .param n => baAppend (ByteArray.empty.push 4) (encodeCNameCanon n)

def decodeCLevelWireAux : Nat → Cursor → Option (CLevel × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (0, c1) => some (.zero, c1)
    | some (1, c1) =>
      match decodeCLevelWireAux f c1 with
      | some (x, c2) => some (.succ x, c2)
      | none => none
    | some (2, c1) =>
      match decodeCLevelWireAux f c1 with
      | none => none
      | some (x, c2) =>
        match decodeCLevelWireAux f c2 with
        | some (y, c3) => some (.max x y, c3)
        | none => none
    | some (3, c1) =>
      match decodeCLevelWireAux f c1 with
      | none => none
      | some (x, c2) =>
        match decodeCLevelWireAux f c2 with
        | some (y, c3) => some (.imax x y, c3)
        | none => none
    | some (4, c1) =>
      match decodeCNameWireAux 64 c1 with
      | some (nm, c2) => some (.param nm, c2)
      | none => none
    | _ => none

def encodeCLevelListCanonAux : List CLevel → ByteArray → ByteArray
  | [], acc => acc
  | l :: rest, acc => encodeCLevelListCanonAux rest (baAppend acc (encodeCLevelCanon l))

def decodeCLevelListWireAux : Nat → Cursor → List CLevel → Option (List CLevel × Cursor)
  | 0, c, rev => some (rev.reverse, c)
  | k + 1, c, rev =>
    match decodeCLevelWireAux 64 c with
    | none => none
    | some (l, c1) => decodeCLevelListWireAux k c1 (l :: rev)

/-- First-order kernel expression (`CExpr`), mirroring `Ix.Expr` with bit-exact canonical wire
    encoding (`encodeCExprCanon` = `ImportManifest.encodeExprCanonV1`!). -/
inductive CExpr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | sort (u : CLevel)
  | const (nm : CName) (us : List CLevel)
  | app (fn arg : CExpr)
  | lam (nm : CName) (bi : Nat) (ty body : CExpr)
  | forallE (nm : CName) (bi : Nat) (ty body : CExpr)
  | letE (nm : CName) (nonDep : Bool) (ty val body : CExpr)
  | natLit (n : Nat)
  | proj (structNm : CName) (idx : Nat) (s : CExpr)
  deriving Inhabited

def cLevelListEq : List CLevel → List CLevel → Bool
  | [], [] => true
  | x :: xs, y :: ys => cLevelEq (cLevelNorm 16 x) (cLevelNorm 16 y) && cLevelListEq xs ys
  | _, _ => false

def cExprEq : CExpr → CExpr → Bool
  | .bvar i, .bvar j => Nat.beq i j
  | .fvar i, .fvar j => Nat.beq i j
  | .sort u, .sort v => cLevelEq (cLevelNorm 16 u) (cLevelNorm 16 v)
  | .const n1 u1, .const n2 u2 => cNameEq n1 n2 && cLevelListEq u1 u2
  | .app f1 a1, .app f2 a2 => cExprEq f1 f2 && cExprEq a1 a2
  | .lam _ _ t1 b1, .lam _ _ t2 b2 => cExprEq t1 t2 && cExprEq b1 b2
  | .forallE _ _ t1 b1, .forallE _ _ t2 b2 => cExprEq t1 t2 && cExprEq b1 b2
  | .letE _ _ t1 v1 b1, .letE _ _ t2 v2 b2 => cExprEq t1 t2 && cExprEq v1 v2 && cExprEq b1 b2
  | .natLit n1, .natLit n2 => Nat.beq n1 n2
  | .proj s1 i1 e1, .proj s2 i2 e2 => cNameEq s1 s2 && Nat.beq i1 i2 && cExprEq e1 e2
  | _, _ => false

/-- Strict deterministic total order on `CExpr` (for cycle-free permutative `SimpV2` rules). -/
def cExprRank : CExpr → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .natLit _ => 2
  | .sort _ => 3
  | .const .. => 4
  | .proj .. => 5
  | .app .. => 6
  | .lam .. => 7
  | .forallE .. => 8
  | .letE .. => 9

def cExprCmp : Nat → CExpr → CExpr → Ordering
  | 0, _, _ => .eq
  | f + 1, a, b =>
    match a, b with
    | .bvar i, .bvar j => if Nat.blt i j then .lt else if Nat.blt j i then .gt else .eq
    | .fvar i, .fvar j => if Nat.blt i j then .lt else if Nat.blt j i then .gt else .eq
    | .natLit i, .natLit j => if Nat.blt i j then .lt else if Nat.blt j i then .gt else .eq
    | .const n1 _, .const n2 _ => cNameCmp n1 n2
    | .proj s1 i1 e1, .proj s2 i2 e2 =>
      match cNameCmp s1 s2 with
      | .eq =>
        if Nat.blt i1 i2 then .lt else if Nat.blt i2 i1 then .gt else cExprCmp f e1 e2
      | o => o
    | .app f1 a1, .app f2 a2 =>
      match cExprCmp f f1 f2 with
      | .eq => cExprCmp f a1 a2
      | o => o
    | .lam _ _ t1 b1, .lam _ _ t2 b2 =>
      match cExprCmp f t1 t2 with
      | .eq => cExprCmp f b1 b2
      | o => o
    | .forallE _ _ t1 b1, .forallE _ _ t2 b2 =>
      match cExprCmp f t1 t2 with
      | .eq => cExprCmp f b1 b2
      | o => o
    | _, _ =>
      let ra := cExprRank a
      let rb := cExprRank b
      if Nat.blt ra rb then .lt else if Nat.blt rb ra then .gt else .eq

def encodeCLevelWire : CLevel → ByteArray
  | .zero => ByteArray.empty.push 0
  | .succ x => baAppend (ByteArray.empty.push 1) (encodeCLevelWire x)
  | .max x y => baAppend (baAppend (ByteArray.empty.push 2) (encodeCLevelWire x)) (encodeCLevelWire y)
  | .imax x y => baAppend (baAppend (ByteArray.empty.push 3) (encodeCLevelWire x)) (encodeCLevelWire y)
  | .param n => baAppend (ByteArray.empty.push 4) (encodeCNameWire n)

def encodeCLevelListWireAux : List CLevel → ByteArray → ByteArray
  | [], acc => acc
  | l :: rest, acc => encodeCLevelListWireAux rest (baAppend acc (encodeCLevelWire l))

/-- Fail-closed prefix wire encoder for `CExpr` (exact inverse of `decodeCExprWireAux`;
    returns `none` on fuel exhaustion — ZERO `0xFF` truncation!). -/
def encodeCExprWireAux : Nat → CExpr → Option ByteArray
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .bvar idx => some (pushU64LEBytes (ByteArray.empty.push 0) idx)
    | .fvar id => some (baAppend (ByteArray.empty.push 1) (encodeCNameWire (.num .anon id)))
    | .sort u => some (baAppend (ByteArray.empty.push 3) (encodeCLevelWire u))
    | .const nm us =>
      let b := baAppend (ByteArray.empty.push 4) (encodeCNameWire nm)
      let b := pushU64LEBytes b us.length
      some (encodeCLevelListWireAux us b)
    | .app fn arg =>
      match encodeCExprWireAux f fn, encodeCExprWireAux f arg with
      | some bf, some ba => some (baAppend (baAppend (ByteArray.empty.push 5) bf) ba)
      | _, _ => none
    | .lam nm bi ty body =>
      match encodeCExprWireAux f ty, encodeCExprWireAux f body with
      | some bt, some bb =>
        let b := (baAppend (ByteArray.empty.push 6) (encodeCNameWire nm)).push (UInt8.ofNat bi)
        some (baAppend (baAppend b bt) bb)
      | _, _ => none
    | .forallE nm bi ty body =>
      match encodeCExprWireAux f ty, encodeCExprWireAux f body with
      | some bt, some bb =>
        let b := (baAppend (ByteArray.empty.push 7) (encodeCNameWire nm)).push (UInt8.ofNat bi)
        some (baAppend (baAppend b bt) bb)
      | _, _ => none
    | .letE nm nonDep ty val body =>
      match encodeCExprWireAux f ty, encodeCExprWireAux f val, encodeCExprWireAux f body with
      | some bt, some bv, some bb =>
        let b := (baAppend (ByteArray.empty.push 8) (encodeCNameWire nm)).push (if nonDep then 1 else 0)
        some (baAppend (baAppend (baAppend b bt) bv) bb)
      | _, _, _ => none
    | .natLit n => some (pushU64LEBytes (ByteArray.empty.push 9) n)
    | .proj structNm idx s =>
      match encodeCExprWireAux f s with
      | some bs =>
        let b := pushU64LEBytes (baAppend (ByteArray.empty.push 12) (encodeCNameWire structNm)) idx
        some (baAppend b bs)
      | none => none

def encodeCExprWire? (e : CExpr) : Option ByteArray :=
  encodeCExprWireAux 4096 e

/-- Fail-closed canonical `encodeExprCanonV1` matching `Ix.Frontend.ImportManifest.encodeExprCanonV1`
    bit-for-bit on every expression within fuel `4096` (returns `none` on fuel exhaustion —
    ZERO `0xFF` truncation collisions!). -/
def encodeCExprCanonAux : Nat → CExpr → Option ByteArray
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .bvar idx => some (pushU64LEBytes (ByteArray.empty.push 0) idx)
    | .fvar id => some (baAppend (ByteArray.empty.push 1) (encodeCNameCanon (.num .anon id)))
    | .sort u => some (baAppend (ByteArray.empty.push 3) (encodeCLevelCanon u))
    | .const nm us =>
      let b := baAppend (ByteArray.empty.push 4) (encodeCNameCanon nm)
      let b := pushU64LEBytes b us.length
      some (encodeCLevelListCanonAux us b)
    | .app fn arg =>
      match encodeCExprCanonAux f fn, encodeCExprCanonAux f arg with
      | some bf, some ba => some (baAppend (baAppend (ByteArray.empty.push 5) bf) ba)
      | _, _ => none
    | .lam nm bi ty body =>
      match encodeCExprCanonAux f ty, encodeCExprCanonAux f body with
      | some bt, some bb =>
        let b := (baAppend (ByteArray.empty.push 6) (encodeCNameCanon nm)).push (UInt8.ofNat bi)
        some (baAppend (baAppend b bt) bb)
      | _, _ => none
    | .forallE nm bi ty body =>
      match encodeCExprCanonAux f ty, encodeCExprCanonAux f body with
      | some bt, some bb =>
        let b := (baAppend (ByteArray.empty.push 7) (encodeCNameCanon nm)).push (UInt8.ofNat bi)
        some (baAppend (baAppend b bt) bb)
      | _, _ => none
    | .letE nm nonDep ty val body =>
      match encodeCExprCanonAux f ty, encodeCExprCanonAux f val, encodeCExprCanonAux f body with
      | some bt, some bv, some bb =>
        let b := (baAppend (ByteArray.empty.push 8) (encodeCNameCanon nm)).push (if nonDep then 1 else 0)
        some (baAppend (baAppend (baAppend b bt) bv) bb)
      | _, _, _ => none
    | .natLit n => some (pushU64LEBytes (ByteArray.empty.push 9) n)
    | .proj structNm idx s =>
      match encodeCExprCanonAux f s with
      | some bs =>
        let b := pushU64LEBytes (baAppend (ByteArray.empty.push 12) (encodeCNameCanon structNm)) idx
        some (baAppend b bs)
      | none => none

def encodeCExprCanon? (e : CExpr) : Option ByteArray :=
  encodeCExprCanonAux 4096 e

/-- Prefix wire `CExpr` decoder (exact inverse of `encodeCExprWireAux`; rejects fvars, mvars,
    unknown tags, invalid binder info, and bidi/control names fail-closed). -/
def decodeCExprWireAux : Nat → Cursor → Option (CExpr × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (0, c1) =>
      match readU64LE? c1 with
      | some (idx, c2) => some (.bvar idx, c2)
      | none => none
    | some (3, c1) =>
      match decodeCLevelWireAux 64 c1 with
      | some (u, c2) => some (.sort u, c2)
      | none => none
    | some (4, c1) =>
      match decodeCNameWireAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readU64LE? c2 with
        | none => none
        | some (nLvls, c3) =>
          if Nat.blt 32 nLvls then none
          else
            match decodeCLevelListWireAux nLvls c3 [] with
            | some (us, c4) => some (.const nm us, c4)
            | none => none
    | some (5, c1) =>
      match decodeCExprWireAux f c1 with
      | none => none
      | some (fn, c2) =>
        match decodeCExprWireAux f c2 with
        | some (arg, c3) => some (.app fn arg, c3)
        | none => none
    | some (6, c1) =>
      match decodeCNameWireAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (bi, c3) =>
          if !Nat.blt bi 4 then none
          else match decodeCExprWireAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprWireAux f c4 with
            | some (body, c5) => some (.lam nm bi ty body, c5)
            | none => none
    | some (7, c1) =>
      match decodeCNameWireAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (bi, c3) =>
          if !Nat.blt bi 4 then none
          else match decodeCExprWireAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprWireAux f c4 with
            | some (body, c5) => some (.forallE nm bi ty body, c5)
            | none => none
    | some (8, c1) =>
      match decodeCNameWireAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (nd, c3) =>
          if !Nat.blt nd 2 then none
          else match decodeCExprWireAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprWireAux f c4 with
            | none => none
            | some (val, c5) =>
              match decodeCExprWireAux f c5 with
              | some (body, c6) => some (.letE nm (Nat.beq nd 1) ty val body, c6)
              | none => none
    | some (9, c1) =>
      match readU64LE? c1 with
      | some (n, c2) => some (.natLit n, c2)
      | none => none
    | some (12, c1) =>
      match decodeCNameWireAux 64 c1 with
      | none => none
      | some (sNm, c2) =>
        match readU64LE? c2 with
        | none => none
        | some (idx, c3) =>
          match decodeCExprWireAux f c3 with
          | some (s, c4) => some (.proj sNm idx s, c4)
          | none => none
    | _ => none

/-! ### ASCII Byte Constants (Zero Raw String Literals!) -/

def bSorryAx : List Nat := [115, 111, 114, 114, 121, 65, 120] -- "sorryAx"
def bLean : List Nat := [76, 101, 97, 110] -- "Lean"
def bTrustCompiler : List Nat := [116, 114, 117, 115, 116, 67, 111, 109, 112, 105, 108, 101, 114]
def bOfReduceBool : List Nat := [111, 102, 82, 101, 100, 117, 99, 101, 66, 111, 111, 108]
def bOfReduceNat : List Nat := [111, 102, 82, 101, 100, 117, 99, 101, 78, 97, 116]
def bIxU : List Nat := [95, 73, 120] -- "_Ix"
def bDecideCert : List Nat := [100, 101, 99, 105, 100, 101, 67, 101, 114, 116]

def bSorry : List Nat := [115, 111, 114, 114, 121]
def bAdmit : List Nat := [97, 100, 109, 105, 116]
def bNativeDecide : List Nat := [110, 97, 116, 105, 118, 101, 95, 100, 101, 99, 105, 100, 101]
def bUnsafe : List Nat := [117, 110, 115, 97, 102, 101]
def bPartial : List Nat := [112, 97, 114, 116, 105, 97, 108]
def bSetOption : List Nat := [115, 101, 116, 95, 111, 112, 116, 105, 111, 110]
def bMacro : List Nat := [109, 97, 99, 114, 111]
def bMacroRules : List Nat := [109, 97, 99, 114, 111, 95, 114, 117, 108, 101, 115] -- "macro_rules"
def bElabRules : List Nat := [101, 108, 97, 98, 95, 114, 117, 108, 101, 115] -- "elab_rules"
def bDeclareSyntaxCat : List Nat :=
  [100, 101, 99, 108, 97, 114, 101, 95, 115, 121, 110, 116, 97, 120, 95, 99, 97, 116] -- "declare_syntax_cat"
def bNotation : List Nat := [110, 111, 116, 97, 116, 105, 111, 110]
def bSyntax : List Nat := [115, 121, 110, 116, 97, 120]

def bModule : List Nat := [109, 111, 100, 117, 108, 101]
def bImport : List Nat := [105, 109, 112, 111, 114, 116]
def bPublic : List Nat := [112, 117, 98, 108, 105, 99]
def bPrivate : List Nat := [112, 114, 105, 118, 97, 116, 101]
def bAll : List Nat := [97, 108, 108]
def bMeta : List Nat := [109, 101, 116, 97]
def bIn : List Nat := [105, 110]

def bDef : List Nat := [100, 101, 102]
def bAbbrev : List Nat := [97, 98, 98, 114, 101, 118]
def bTheorem : List Nat := [116, 104, 101, 111, 114, 101, 109]
def bOpaque : List Nat := [111, 112, 97, 113, 117, 101]
def bAxiom : List Nat := [97, 120, 105, 111, 109]
def bInductive : List Nat := [105, 110, 100, 117, 99, 116, 105, 118, 101]
def bStructure : List Nat := [115, 116, 114, 117, 99, 116, 117, 114, 101]
def bClass : List Nat := [99, 108, 97, 115, 115]
def bInstance : List Nat := [105, 110, 115, 116, 97, 110, 99, 101]
def bWhere : List Nat := [119, 104, 101, 114, 101]

def bProp : List Nat := [80, 114, 111, 112]
def bType : List Nat := [84, 121, 112, 101]
def bSort : List Nat := [83, 111, 114, 116]
def bFun : List Nat := [102, 117, 110]
def bForall : List Nat := [102, 111, 114, 97, 108, 108]
def bLet : List Nat := [108, 101, 116]
def bBy : List Nat := [98, 121]
def bTrue : List Nat := [116, 114, 117, 101]
def bFalse : List Nat := [102, 97, 108, 115, 101]
def bTrueCap : List Nat := [84, 114, 117, 101]
def bFalseCap : List Nat := [70, 97, 108, 115, 101]
def bNat : List Nat := [78, 97, 116]
def bBool : List Nat := [66, 111, 111, 108]
def bEq : List Nat := [69, 113]
def bRefl : List Nat := [114, 101, 102, 108]
def bSymm : List Nat := [115, 121, 109, 109]
def bTrans : List Nat := [116, 114, 97, 110, 115]
def bCongrArg : List Nat := [99, 111, 110, 103, 114, 65, 114, 103]
def bCongrFun : List Nat := [99, 111, 110, 103, 114, 70, 117, 110]
def bZero : List Nat := [122, 101, 114, 111]
def bSucc : List Nat := [115, 117, 99, 99]
def bAdd : List Nat := [97, 100, 100]
def bMk : List Nat := [109, 107]
def bRec : List Nat := [114, 101, 99]
def bIntro : List Nat := [105, 110, 116, 114, 111]
def bIntros : List Nat := [105, 110, 116, 114, 111, 115]
def bRfl : List Nat := [114, 102, 108]
def bTrivial : List Nat := [116, 114, 105, 118, 105, 97, 108]
def bExact : List Nat := [101, 120, 97, 99, 116]
def bAssumption : List Nat := [97, 115, 115, 117, 109, 112, 116, 105, 111, 110]
def bSimp : List Nat := [115, 105, 109, 112]
def bOnly : List Nat := [111, 110, 108, 121]
def bDone : List Nat := [100, 111, 110, 101]

/-- Domain tag `"ix/elab/wit/v2\x00\x00"` (16 bytes, matching `VerifyElabV2.witnessTermDigest`). -/
def domWitV2 : List Nat := [105, 120, 47, 101, 108, 97, 98, 47, 119, 105, 116, 47, 118, 50, 0, 0]

/-- Domain tag `"ix/elab/witb/v2\x00"` (16 bytes, matching `ProofWitnessBundleV2.computeDigest`). -/
def domWitBundleV2 : List Nat := [105, 120, 47, 101, 108, 97, 98, 47, 119, 105, 116, 98, 47, 118, 50, 0]

/-- Pollack Defense 5 banned axiom check (matches `ImportManifest.isBannedAxiomName`). -/
def isBannedCAxiomName (nm : CName) : Bool :=
  cNameEq nm (mkCSimple bSorryAx) ||
  cNameEq nm (mkCStr2 bLean bTrustCompiler) ||
  cNameEq nm (mkCStr2 bLean bOfReduceBool) ||
  cNameEq nm (mkCStr2 bLean bOfReduceNat) ||
  cNameEq nm (mkCStr2 bIxU bDecideCert)

def cExprMentionsBannedAxiom : CExpr → Bool
  | .const nm _ => isBannedCAxiomName nm
  | .app f a => cExprMentionsBannedAxiom f || cExprMentionsBannedAxiom a
  | .lam _ _ t b => cExprMentionsBannedAxiom t || cExprMentionsBannedAxiom b
  | .forallE _ _ t b => cExprMentionsBannedAxiom t || cExprMentionsBannedAxiom b
  | .letE _ _ t v b =>
    cExprMentionsBannedAxiom t || cExprMentionsBannedAxiom v || cExprMentionsBannedAxiom b
  | .proj _ _ s => cExprMentionsBannedAxiom s
  | _ => false

def cHasLooseBVarsAt : CExpr → Nat → Bool
  | .bvar i, c => Nat.ble c i
  | .app f a, c => cHasLooseBVarsAt f c || cHasLooseBVarsAt a c
  | .lam _ _ t b, c => cHasLooseBVarsAt t c || cHasLooseBVarsAt b (c + 1)
  | .forallE _ _ t b, c => cHasLooseBVarsAt t c || cHasLooseBVarsAt b (c + 1)
  | .letE _ _ t v b, c => cHasLooseBVarsAt t c || cHasLooseBVarsAt v c || cHasLooseBVarsAt b (c + 1)
  | .proj _ _ s, c => cHasLooseBVarsAt s c
  | _, _ => false

def cHasLooseBVars (e : CExpr) : Bool := cHasLooseBVarsAt e 0

def cHasFVar : CExpr → Bool
  | .fvar _ => true
  | .app f a => cHasFVar f || cHasFVar a
  | .lam _ _ t b => cHasFVar t || cHasFVar b
  | .forallE _ _ t b => cHasFVar t || cHasFVar b
  | .letE _ _ t v b => cHasFVar t || cHasFVar v || cHasFVar b
  | .proj _ _ s => cHasFVar s
  | _ => false

/-! ## Section 5: Tier-1 `ProofWitnessBundleV2` Codec & Validation (Bit-Exact with `VerifyElabV2`) -/

structure TheoremProofWitnessCore where
  declName      : CName
  levelParams   : List CName
  proofTerm     : CExpr
  witnessDigest : ByteArray -- 64 B B2M16
  deriving Inhabited

/-- Fail-closed `B2M16` witness term digest matching `Ix.Frontend.VerifyElabV2.witnessTermDigest`
    bit-for-bit (returns `none` on expression encoding fuel exhaustion — zero `0xFF` collisions!). -/
def witnessTermDigestCore? (declName : CName) (levelParams : List CName)
    (proofTerm : CExpr) : Option ByteArray :=
  match encodeCExprCanon? proofTerm with
  | none => none
  | some encPt =>
    let payload := baAppend (baAppend (encodeCNameCanon declName) (encodeCNameListCanon levelParams)) encPt
    some (hashDomainBytes domWitV2 payload)

def computeBundlePayloadAux? : List TheoremProofWitnessCore → ByteArray → Option ByteArray
  | [], acc => some acc
  | w :: rest, acc =>
    match encodeCExprCanon? w.proofTerm with
    | none => none
    | some encPt =>
      let b1 := baAppend acc (encodeCNameCanon w.declName)
      let b2 := baAppend b1 (encodeCNameListCanon w.levelParams)
      let b3 := baAppend b2 w.witnessDigest
      let b4 := baAppend b3 encPt
      computeBundlePayloadAux? rest b4

/-- Fail-closed `B2M16` bundle digest matching `ProofWitnessBundleV2.computeDigest` bit-for-bit! -/
def computeBundleDigestCore? (ws : List TheoremProofWitnessCore) : Option ByteArray :=
  match computeBundlePayloadAux? ws (pushU64LEBytes ByteArray.empty ws.length) with
  | none => none
  | some payload => some (hashDomainBytes domWitBundleV2 payload)

def cNameInList (nm : CName) : List CName → Bool
  | [] => false
  | x :: xs => cNameEq nm x || cNameInList nm xs

def validateWitnessListCore : List TheoremProofWitnessCore → List CName → Bool
  | [], _ => true
  | w :: rest, seen =>
    if cNameInList w.declName seen then false
    else if !Nat.beq w.witnessDigest.size 64 then false
    else
      match witnessTermDigestCore? w.declName w.levelParams w.proofTerm with
      | none => false
      | some expW =>
        if !baEq w.witnessDigest expW then false
        else if cHasLooseBVars w.proofTerm || cHasFVar w.proofTerm then false
        else if cExprMentionsBannedAxiom w.proofTerm then false
        else validateWitnessListCore rest (w.declName :: seen)

/-- Validate `ProofWitnessBundleV2` against `expectedDigest` (matches `VerifyElabV2.validateProofWitnessBundleV2`). -/
def validateProofWitnessBundleCore (ws : List TheoremProofWitnessCore) (expectedDigest : ByteArray) : Bool :=
  match ws with
  | [] => false
  | _ =>
    if !validateWitnessListCore ws [] then false
    else match computeBundleDigestCore? ws with
    | none => false
    | some actual => baEq actual expectedDigest

def decodeWitnessEntry? (c : Cursor) : Option (TheoremProofWitnessCore × Cursor) :=
  match decodeCNameWireAux 64 c with
  | none => none
  | some (declName, c1) =>
    match readU64LE? c1 with
    | none => none
    | some (nLvls, c2) =>
      if Nat.blt 32 nLvls then none
      else match decodeCNameListWireAux nLvls c2 [] with
      | none => none
      | some (levelParams, c3) =>
        match readExactBytes? c3 64 with
        | none => none
        | some (witnessDigest, c4) =>
          match decodeCExprWireAux 512 c4 with
          | none => none
          | some (proofTerm, c5) =>
            some ({ declName, levelParams, proofTerm, witnessDigest }, c5)

def decodeWitnessListAux : Nat → Cursor → List TheoremProofWitnessCore →
    Option (List TheoremProofWitnessCore × Cursor)
  | 0, c, rev => some (rev.reverse, c)
  | k + 1, c, rev =>
    match decodeWitnessEntry? c with
    | none => none
    | some (w, c1) => decodeWitnessListAux k c1 (w :: rev)

def decodeWitnessBundle? (c : Cursor) : Option (List TheoremProofWitnessCore × Cursor) :=
  match readU32LE? c with
  | none => none
  | some (cnt, c1) =>
    if Nat.blt 64 cnt then none
    else decodeWitnessListAux cnt c1 []

def findWitnessByName? (nm : CName) : List TheoremProofWitnessCore → Option TheoremProofWitnessCore
  | [] => none
  | w :: rest => if cNameEq w.declName nm then some w else findWitnessByName? nm rest

/-! ## Section 6: Safe `set_option` Allowlist & Comment-Aware Pollack Defense 1 -/

inductive COptionVal where
  | ofBool (b : Bool)
  | ofNat (n : Nat)
  | ofBytes (bs : List Nat)
  deriving Inhabited

def bAutoImplicit : List Nat := [97, 117, 116, 111, 73, 109, 112, 108, 105, 99, 105, 116]
def bRelaxedAutoImplicit : List Nat :=
  [114, 101, 108, 97, 120, 101, 100, 65, 117, 116, 111, 73, 109, 112, 108, 105, 99, 105, 116]
def bDebug : List Nat := [100, 101, 98, 117, 103]
def bDebugDot : List Nat := [100, 101, 98, 117, 103, 46]
def bCompiler : List Nat := [99, 111, 109, 112, 105, 108, 101, 114]
def bCompilerDot : List Nat := [99, 111, 109, 112, 105, 108, 101, 114, 46]
def bUnsafeDot : List Nat := [117, 110, 115, 97, 102, 101, 46]

def bOptMaxSynth : List Nat :=
  [109, 97, 120, 83, 121, 110, 116, 104, 80, 101, 110, 100, 105, 110, 103, 68, 101, 112, 116, 104]
def bOptMaxRec : List Nat := [109, 97, 120, 82, 101, 99, 68, 101, 112, 116, 104]
def bOptMaxHb : List Nat := [109, 97, 120, 72, 101, 97, 114, 116, 98, 101, 97, 116, 115]
def bOptRespTrans : List Nat :=
  [98, 97, 99, 107, 119, 97, 114, 100, 46, 105, 115, 68, 101, 102, 69, 113, 46,
   114, 101, 115, 112, 101, 99, 116, 84, 114, 97, 110, 115, 112, 97, 114, 101, 110, 99, 121]
def bOptRespTransTypes : List Nat := bOptRespTrans ++ [46, 116, 121, 112, 101, 115]
def bOptRespTransSmart : List Nat :=
  bOptRespTrans ++ [46, 115, 109, 97, 114, 116, 85, 110, 102, 111, 108, 100, 105, 110, 103]
def bOptRespTransInst : List Nat :=
  bOptRespTrans ++ [46, 105, 110, 115, 116, 97, 110, 99, 101, 83, 101, 97, 114, 99, 104, 84, 121, 112, 101, 115]
def bOptDefeqAttrib : List Nat :=
  [98, 97, 99, 107, 119, 97, 114, 100, 46, 100, 101, 102, 101, 113, 65, 116, 116, 114, 105, 98, 46,
   117, 115, 101, 66, 97, 99, 107, 119, 97, 114, 100]
def bOptPrivInPub : List Nat :=
  [98, 97, 99, 107, 119, 97, 114, 100, 46, 112, 114, 105, 118, 97, 116, 101, 73, 110, 80, 117, 98, 108, 105, 99]
def bOptPrivInPubWarn : List Nat := bOptPrivInPub ++ [46, 119, 97, 114, 110]
def bOptWrapInst : List Nat :=
  [98, 97, 99, 107, 119, 97, 114, 100, 46, 105, 110, 102, 101, 114, 73, 110, 115, 116, 97, 110, 99, 101, 65, 115, 46,
   119, 114, 97, 112, 46, 105, 110, 115, 116, 97, 110, 99, 101, 115]
def bOptQuotPrecheck : List Nat := [113, 117, 111, 116, 80, 114, 101, 99, 104, 101, 99, 107]
def bOptGenSizeOf : List Nat := [103, 101, 110, 83, 105, 122, 101, 79, 102, 83, 112, 101, 99]
def bOptGenInj : List Nat := [103, 101, 110, 73, 110, 106, 101, 99, 116, 105, 118, 105, 116, 121]
def bPpDot : List Nat := [112, 112, 46]
def bLinterDot : List Nat := [108, 105, 110, 116, 101, 114, 46]

/-- Exact circuit mirror of `ImportManifestV2.isExplicitlyBannedOption`. -/
def isExplicitlyBannedOptionBytes (nm : List Nat) : Bool :=
  bytesEq nm bAutoImplicit ||
  bytesEq nm bRelaxedAutoImplicit ||
  bytesEq nm bDebug || bytesHasPrefix nm bDebugDot ||
  bytesEq nm bCompiler || bytesHasPrefix nm bCompilerDot ||
  bytesEq nm bUnsafe || bytesHasPrefix nm bUnsafeDot ||
  bytesHasSubstr nm bUnsafe

/-- Exact circuit mirror of `ImportManifestV2.isAllowlistedSafeOption`. -/
def isAllowlistedSafeOptionBytes (nm : List Nat) : Bool :=
  !isExplicitlyBannedOptionBytes nm && (
    bytesEq nm bOptMaxSynth ||
    bytesEq nm bOptMaxRec ||
    bytesEq nm bOptMaxHb ||
    bytesEq nm bOptRespTrans ||
    bytesEq nm bOptRespTransTypes ||
    bytesEq nm bOptRespTransSmart ||
    bytesEq nm bOptRespTransInst ||
    bytesEq nm bOptDefeqAttrib ||
    bytesEq nm bOptPrivInPub ||
    bytesEq nm bOptPrivInPubWarn ||
    bytesEq nm bOptWrapInst ||
    bytesEq nm bOptQuotPrecheck ||
    bytesEq nm bOptGenSizeOf ||
    bytesEq nm bOptGenInj ||
    (bytesHasPrefix nm bPpDot && Nat.blt 3 nm.length) ||
    (bytesHasPrefix nm bLinterDot && Nat.blt 7 nm.length)
  )

/-- Exact circuit mirror of `ImportManifestV2.validateSafeOptionEntry`. -/
def validateSafeOptionBytes (nm : List Nat) (val : COptionVal) : Bool :=
  if !validateUtf8SourceSafeBytes nm then false
  else if isExplicitlyBannedOptionBytes nm then false
  else if !isAllowlistedSafeOptionBytes nm then false
  else if bytesEq nm bOptMaxSynth then
    match val with | .ofNat n => Nat.ble n 32 | _ => false
  else if bytesEq nm bOptMaxRec then
    match val with | .ofNat n => Nat.blt 0 n && Nat.ble n 1000000 | _ => false
  else if bytesEq nm bOptMaxHb then
    match val with | .ofNat _ => true | _ => false
  else if bytesEq nm bOptRespTrans || bytesEq nm bOptRespTransTypes ||
          bytesEq nm bOptRespTransSmart || bytesEq nm bOptRespTransInst ||
          bytesEq nm bOptDefeqAttrib || bytesEq nm bOptPrivInPub ||
          bytesEq nm bOptPrivInPubWarn || bytesEq nm bOptWrapInst ||
          bytesEq nm bOptQuotPrecheck || bytesEq nm bOptGenSizeOf ||
          bytesEq nm bOptGenInj then
    match val with | .ofBool _ => true | _ => false
  else
    match val with
    | .ofBytes s => validateUtf8SourceSafeBytes s
    | _ => true

/-- Strip Lean `-- ...` line comments and nested `/- ... -/` block comments
    (matching `ImportManifest.stripLeanComments`, blocking comment-interleaved option bypasses!). -/
def stripLeanCommentsBytesAux : Nat → List Nat → Nat → Bool → Bool → List Nat → List Nat
  | 0, _, _, _, _, rev => rev.reverse
  | _, [], _, _, _, rev => rev.reverse
  | f + 1, b :: rest, depth, inLine, inStr, rev =>
    if inLine then
      if Nat.beq b 10 then stripLeanCommentsBytesAux f rest 0 false false (10 :: rev)
      else stripLeanCommentsBytesAux f rest 0 true false rev
    else if Nat.blt 0 depth then
      if Nat.beq b 47 then -- '/'
        match rest with
        | 45 :: r2 => stripLeanCommentsBytesAux f r2 (depth + 1) false false rev
        | _ => stripLeanCommentsBytesAux f rest depth false false rev
      else if Nat.beq b 45 then -- '-'
        match rest with
        | 47 :: r2 => stripLeanCommentsBytesAux f r2 (depth - 1) false false (32 :: rev)
        | _ => stripLeanCommentsBytesAux f rest depth false false rev
      else stripLeanCommentsBytesAux f rest depth false false rev
    else if inStr then
      if Nat.beq b 92 then -- '\\'
        match rest with
        | b2 :: r2 => stripLeanCommentsBytesAux f r2 0 false true (b2 :: 92 :: rev)
        | [] => (92 :: rev).reverse
      else if Nat.beq b 34 then -- '"'
        stripLeanCommentsBytesAux f rest 0 false false (34 :: rev)
      else stripLeanCommentsBytesAux f rest 0 false true (b :: rev)
    else
      if Nat.beq b 34 then stripLeanCommentsBytesAux f rest 0 false true (34 :: rev)
      else if Nat.beq b 45 then
        match rest with
        | 45 :: r2 => stripLeanCommentsBytesAux f r2 0 true false (32 :: rev)
        | _ => stripLeanCommentsBytesAux f rest 0 false false (b :: rev)
      else if Nat.beq b 47 then
        match rest with
        | 45 :: r2 => stripLeanCommentsBytesAux f r2 1 false false (32 :: rev)
        | _ => stripLeanCommentsBytesAux f rest 0 false false (b :: rev)
      else stripLeanCommentsBytesAux f rest 0 false false (b :: rev)

def stripLeanCommentsBytes (bs : List Nat) : List Nat :=
  stripLeanCommentsBytesAux (bs.length + 1) bs 0 false false []

/-- Collapse runs of ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) into a single space (`32`),
    trimming leading whitespace (used by raw-text Pollack Defense 1 banned-option scan). -/
def normalizeWsBytesAux : List Nat → Bool → List Nat → List Nat
  | [], _, rev => rev.reverse
  | b :: rest, prevWs, rev =>
    if Nat.beq b 32 || Nat.beq b 9 || Nat.beq b 10 || Nat.beq b 13 then
      normalizeWsBytesAux rest true rev
    else
      let rev1 := if prevWs && !rev.isEmpty then 32 :: rev else rev
      normalizeWsBytesAux rest false (b :: rev1)

def normalizeWsBytes (bs : List Nat) : List Nat :=
  normalizeWsBytesAux bs false []

def bSetOptAutoTrue : List Nat := bSetOption ++ [32] ++ bAutoImplicit ++ [32] ++ bTrue
def bSetOptRelaxedTrue : List Nat := bSetOption ++ [32] ++ bRelaxedAutoImplicit ++ [32] ++ bTrue
def bSetOptAutoOne : List Nat := bSetOption ++ [32] ++ bAutoImplicit ++ [32, 49]
def bSetOptRelaxedOne : List Nat := bSetOption ++ [32] ++ bRelaxedAutoImplicit ++ [32, 49]

/-- Check normalized raw or stripped text bytes for hard-banned `set_option autoImplicit` /
    `relaxedAutoImplicit` directives (matches `ImportManifest.checkNoBannedAutoImplicitOptionStrict`). -/
def checkNoBannedAutoImplicitOneBytes (bs : List Nat) : Bool :=
  let norm := normalizeWsBytes bs
  !bytesHasSubstr norm bSetOptAutoTrue &&
  !bytesHasSubstr norm bSetOptRelaxedTrue &&
  !bytesHasSubstr norm bSetOptAutoOne &&
  !bytesHasSubstr norm bSetOptRelaxedOne

def checkNoBannedAutoImplicitRawBytes (srcBytes : List Nat) : Bool :=
  checkNoBannedAutoImplicitOneBytes srcBytes &&
  checkNoBannedAutoImplicitOneBytes (stripLeanCommentsBytes srcBytes)

/-! ## Section 7: Pure First-Order Lean Lexer & Surface Parser (Zero `Lit.str`) -/

inductive CTok where
  | ident (bs : List Nat)
  | num (n : Nat)
  | strLit (bs : List Nat)
  | sym (bs : List Nat)
  deriving Inhabited

def isWsByte (b : Nat) : Bool :=
  Nat.beq b 32 || Nat.beq b 9 || Nat.beq b 10 || Nat.beq b 13

def isDigitByte (b : Nat) : Bool :=
  Nat.ble 48 b && Nat.ble b 57

def isIdentStartByte (b : Nat) : Bool :=
  (Nat.ble 65 b && Nat.ble b 90) ||
  (Nat.ble 97 b && Nat.ble b 122) ||
  Nat.beq b 95 -- '_'

def isIdentContByte (b : Nat) : Bool :=
  isIdentStartByte b || isDigitByte b || Nat.beq b 39 || Nat.beq b 46 -- '\'' or '.'

def scanIdentLoop : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, rest, rev => (rev.reverse, rest)
  | _, [], rev => (rev.reverse, [])
  | f + 1, b :: rest, rev =>
    if isIdentContByte b then scanIdentLoop f rest (b :: rev)
    else (rev.reverse, b :: rest)

def scanNumLoop : Nat → List Nat → Nat → Nat × List Nat
  | 0, rest, acc => (acc, rest)
  | _, [], acc => (acc, [])
  | f + 1, b :: rest, acc =>
    if isDigitByte b then scanNumLoop f rest (acc * 10 + (b - 48))
    else (acc, b :: rest)

/-- Scan a double-quoted Lean string literal `"..."` (handling `\` escapes, fail-closed on EOF). -/
def scanStrLitLoop : Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, _, _ => none
  | _, [], _ => none
  | f + 1, b :: rest, rev =>
    if Nat.beq b 34 then some (rev.reverse, rest) -- closing '"'
    else if Nat.beq b 92 then -- '\\'
      match rest with
      | b2 :: r2 => scanStrLitLoop f r2 (b2 :: rev)
      | [] => none
    else scanStrLitLoop f rest (b :: rev)

/-- Lex comment-stripped Lean source bytes into a flat token stream (including string literals). -/
def lexSourceAux : Nat → List Nat → List CTok → Option (List CTok)
  | 0, [], rev => some rev.reverse
  | 0, _ :: _, _ => none
  | _, [], rev => some rev.reverse
  | f + 1, b :: rest, rev =>
    if isWsByte b then lexSourceAux f rest rev
    else if Nat.beq b 34 then -- '"' string literal
      match scanStrLitLoop f rest [] with
      | none => none
      | some (sBs, r1) => lexSourceAux f r1 (.strLit sBs :: rev)
    else if isIdentStartByte b then
      let (idBs, r1) := scanIdentLoop f rest [b]
      lexSourceAux f r1 (.ident idBs :: rev)
    else if isDigitByte b then
      let (n, r1) := scanNumLoop f rest (b - 48)
      lexSourceAux f r1 (.num n :: rev)
    else if Nat.beq b 58 then -- ':' or ':='
      match rest with
      | 61 :: r1 => lexSourceAux f r1 (.sym [58, 61] :: rev)
      | _ => lexSourceAux f rest (.sym [58] :: rev)
    else if Nat.beq b 61 then -- '=' or '=>'
      match rest with
      | 62 :: r1 => lexSourceAux f r1 (.sym [61, 62] :: rev)
      | _ => lexSourceAux f rest (.sym [61] :: rev)
    else if Nat.beq b 45 then -- '-' or '->'
      match rest with
      | 62 :: r1 => lexSourceAux f r1 (.sym [45, 62] :: rev)
      | _ => lexSourceAux f rest (.sym [45] :: rev)
    else if Nat.beq b 226 then -- 3-byte UTF-8 Unicode operators: → (226 134 146), ∀ (226 136 128)
      match rest with
      | 134 :: 146 :: r2 => lexSourceAux f r2 (.sym [45, 62] :: rev) -- → normalized to ->
      | 136 :: 128 :: r2 => lexSourceAux f r2 (.ident bForall :: rev) -- ∀ normalized to forall
      | _ => none
    else
      -- Single-char punctuation: ( ) { } [ ] , ; | + .
      lexSourceAux f rest (.sym [b] :: rev)

def lexSourceBytes (srcBytes : List Nat) : Option (List CTok) :=
  let stripped := stripLeanCommentsBytes srcBytes
  lexSourceAux (stripped.length + 1) stripped []

/-- Parse a dot-separated identifier byte list into a `CName` (e.g. `Nat.zero` → `.str (.str .anon "Nat") "zero"`). -/
def splitDotBytesAux : List Nat → List Nat → List (List Nat) → List (List Nat)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | b :: rest, cur, acc =>
    if Nat.beq b 46 then splitDotBytesAux rest [] (cur.reverse :: acc)
    else splitDotBytesAux rest (b :: cur) acc

def cNameOfDottedBytesAux : List (List Nat) → CName → CName
  | [], acc => acc
  | seg :: rest, acc => cNameOfDottedBytesAux rest (.str acc seg)

def cNameOfDottedBytes (bs : List Nat) : CName :=
  cNameOfDottedBytesAux (splitDotBytesAux bs [] []) .anon

def parseNatBytesAux : List Nat → Nat → Option Nat
  | [], acc => some acc
  | b :: rest, acc =>
    if isDigitByte b then parseNatBytesAux rest (acc * 10 + (b - 48)) else none

def parseOptionValTok? : CTok → Option COptionVal
  | .ident bs =>
    if bytesEq bs bTrue then some (.ofBool true)
    else if bytesEq bs bFalse then some (.ofBool false)
    else none
  | .num n => some (.ofNat n)
  | .strLit bs => some (.ofBytes bs)
  | _ => none

/-- Surface syntax AST for terms, tactics, and module declarations. -/
inductive CTac where
  | rfl
  | trivial
  | intro (names : List (List Nat))
  | exact (tm : List CTok)
  | assumption
  | simp (onlyMode : Bool) (rules : List (List Nat))
  | done
  | opaqueTactic (head : List Nat) (rawToks : List CTok) -- allowed ONLY on Tier-1 witnessed theorems!
  deriving Inhabited

inductive STerm where
  | ident (bs : List Nat)
  | natLit (n : Nat)
  | sort (u : Nat) -- 0=Prop, 1=Type, n=Sort n
  | app (fn arg : STerm)
  | lam (nm : List Nat) (ty? : Option STerm) (body : STerm)
  | forallE (nm : List Nat) (bi : Nat) (ty body : STerm)
  | letE (nm : List Nat) (ty? : Option STerm) (val body : STerm)
  | eq (lhs rhs : STerm)
  | add (lhs rhs : STerm)
  | proj (base : STerm) (field : List Nat)
  | byTacs (tacs : List CTac)
  deriving Inhabited

structure SBinder where
  name : List Nat
  bi   : Nat -- 0=default, 1=implicit, 3=instImplicit
  ty   : STerm
  deriving Inhabited

inductive SDeclKind where
  | defn
  | abbrev
  | thm
  | opaq
  | axio
  | induct
  | struct
  | cls
  | inst
  deriving BEq, DecidableEq, Inhabited

structure SCtorDecl where
  name : List Nat
  ty   : STerm
  deriving Inhabited

structure SFieldDecl where
  name : List Nat
  ty   : STerm
  deriving Inhabited

structure SDecl where
  kind         : SDeclKind
  isPrivate    : Bool
  isUnsafe     : Bool
  isPartial    : Bool
  respectTrans : Bool := true
  name         : List Nat
  binders      : List SBinder
  retType?     : Option STerm
  body?        : Option STerm
  ctors        : List SCtorDecl
  fields       : List SFieldDecl
  whereToks    : List CTok
  deriving Inhabited

structure SModule where
  isModuleFile       : Bool
  respectTrans       : Bool
  imports            : List (Bool × Bool × List Nat) -- (isExported, importAll, modName)
  options            : List (List Nat × COptionVal)
  decls              : List SDecl
  deriving Inhabited

def tokIsIdent (bs : List Nat) : CTok → Bool
  | .ident x => bytesEq x bs
  | _ => false

def tokIsSym (bs : List Nat) : CTok → Bool
  | .sym x => bytesEq x bs
  | _ => false

def isDeclStarterTok : CTok → Bool
  | .ident bs =>
    bytesEq bs bDef || bytesEq bs bAbbrev || bytesEq bs bTheorem ||
    bytesEq bs bOpaque || bytesEq bs bAxiom || bytesEq bs bInductive ||
    bytesEq bs bStructure || bytesEq bs bClass || bytesEq bs bInstance ||
    bytesEq bs bPrivate || bytesEq bs bPublic || bytesEq bs bUnsafe ||
    bytesEq bs bPartial || bytesEq bs bSetOption || bytesEq bs bImport ||
    bytesEq bs bModule
  | _ => false

def isTacticNameTok : CTok → Bool
  | .ident bs =>
    bytesEq bs bRfl || bytesEq bs bTrivial || bytesEq bs bIntro || bytesEq bs bIntros ||
    bytesEq bs bExact || bytesEq bs bAssumption || bytesEq bs bSimp || bytesEq bs bDone ||
    bytesEq bs bSorry || bytesEq bs bAdmit || bytesEq bs bNativeDecide
  | _ => false

def isForbiddenSmuggleBytes (bs : List Nat) : Bool :=
  bytesEq bs bSetOption || bytesEq bs bSorry || bytesEq bs bSorryAx ||
  bytesEq bs bAdmit || bytesEq bs bNativeDecide || bytesEq bs bDecideCert ||
  bytesEq bs bOfReduceBool || bytesEq bs bOfReduceNat || bytesEq bs bTrustCompiler ||
  bytesEq bs bMacro || bytesEq bs bMacroRules || bytesEq bs bElabRules ||
  bytesEq bs bDeclareSyntaxCat || bytesEq bs bAxiom || bytesEq bs bNotation ||
  bytesEq bs bSyntax || bytesEq bs bUnsafe || bytesEq bs bPartial ||
  bytesEq bs (bIxU ++ [46] ++ bDecideCert) ||
  bytesEq bs (bLean ++ [46] ++ bOfReduceBool) ||
  bytesEq bs (bLean ++ [46] ++ bOfReduceNat) ||
  bytesEq bs (bLean ++ [46] ++ bTrustCompiler)

/-- Check a raw token list for smuggled commands/macros/sorry/oracle tokens (Tier-1 anti-smuggling). -/
def checkToksNoSmuggling : List CTok → Bool
  | [] => true
  | .ident bs :: rest => !isForbiddenSmuggleBytes bs && checkToksNoSmuggling rest
  | _ :: rest => checkToksNoSmuggling rest

def checkTacNoSmuggling : CTac → Bool
  | .rfl | .trivial | .assumption | .done => true
  | .intro ns => ns.all (fun n => !isForbiddenSmuggleBytes n)
  | .exact ts => checkToksNoSmuggling ts
  | .simp _ rs => rs.all (fun r => !isForbiddenSmuggleBytes r)
  | .opaqueTactic head ts => !isForbiddenSmuggleBytes head && checkToksNoSmuggling ts

def checkSTermNoSmuggling : STerm → Bool
  | .ident bs => !isForbiddenSmuggleBytes bs
  | .natLit _ | .sort _ => true
  | .app f a => checkSTermNoSmuggling f && checkSTermNoSmuggling a
  | .lam nm ty? b =>
    !isForbiddenSmuggleBytes nm &&
    (match ty? with | some t => checkSTermNoSmuggling t | none => true) &&
    checkSTermNoSmuggling b
  | .forallE nm _ t b =>
    !isForbiddenSmuggleBytes nm && checkSTermNoSmuggling t && checkSTermNoSmuggling b
  | .letE nm ty? v b =>
    !isForbiddenSmuggleBytes nm &&
    (match ty? with | some t => checkSTermNoSmuggling t | none => true) &&
    checkSTermNoSmuggling v && checkSTermNoSmuggling b
  | .eq a b | .add a b => checkSTermNoSmuggling a && checkSTermNoSmuggling b
  | .proj b f => checkSTermNoSmuggling b && !isForbiddenSmuggleBytes f
  | .byTacs tacs => tacs.all checkTacNoSmuggling

/-- Collect tokens until next `;`, `where`, or declaration starter. -/
def takeTacArgToks : Nat → List CTok → List CTok → List CTok × List CTok
  | 0, ts, rev => (rev.reverse, ts)
  | _, [], rev => (rev.reverse, [])
  | f + 1, t :: rest, rev =>
    if tokIsSym [59] t || tokIsIdent bWhere t || isDeclStarterTok t || isTacticNameTok t then
      (rev.reverse, t :: rest)
    else takeTacArgToks f rest (t :: rev)

def parseIdentListBracketAux : Nat → List CTok → List (List Nat) → Option (List (List Nat) × List CTok)
  | 0, _, _ => none
  | _, [], _ => none
  | f + 1, t :: rest, rev =>
    if tokIsSym [93] t then some (rev.reverse, rest) -- ']'
    else if tokIsSym [44] t then parseIdentListBracketAux f rest rev -- ','
    else match t with
      | .ident bs => parseIdentListBracketAux f rest (bs :: rev)
      | _ => none

def parseIntroNamesAux : Nat → List CTok → List (List Nat) → List (List Nat) × List CTok
  | 0, ts, rev => (rev.reverse, ts)
  | _, [], rev => (rev.reverse, [])
  | f + 1, t :: rest, rev =>
    if tokIsSym [59] t || tokIsIdent bWhere t || isDeclStarterTok t || isTacticNameTok t then
      (rev.reverse, t :: rest)
    else match t with
      | .ident bs => parseIntroNamesAux f rest (bs :: rev)
      | _ => (rev.reverse, t :: rest)

/-- Parse a tactic sequence after `by`. -/
def parseTacticSeqAux : Nat → List CTok → List CTac → Option (List CTac × List CTok)
  | 0, ts, rev => some (rev.reverse, ts)
  | _, [], rev => some (rev.reverse, [])
  | f + 1, t :: rest, rev =>
    if tokIsSym [59] t then parseTacticSeqAux f rest rev
    else if tokIsIdent bWhere t || isDeclStarterTok t || tokIsSym [41] t then
      some (rev.reverse, t :: rest)
    else match t with
    | .ident bs =>
      if bytesEq bs bRfl then parseTacticSeqAux f rest (.rfl :: rev)
      else if bytesEq bs bTrivial then parseTacticSeqAux f rest (.trivial :: rev)
      else if bytesEq bs bAssumption then parseTacticSeqAux f rest (.assumption :: rev)
      else if bytesEq bs bDone then parseTacticSeqAux f rest (.done :: rev)
      else if bytesEq bs bIntro || bytesEq bs bIntros then
        let (ns, r1) := parseIntroNamesAux f rest []
        parseTacticSeqAux f r1 (.intro ns :: rev)
      else if bytesEq bs bExact then
        let (ts, r1) := takeTacArgToks f rest []
        parseTacticSeqAux f r1 (.exact ts :: rev)
      else if bytesEq bs bSimp then
        let (onlyMode, r1) := match rest with
          | t1 :: r' => if tokIsIdent bOnly t1 then (true, r') else (false, rest)
          | [] => (false, [])
        match r1 with
        | .sym [91] :: r2 => -- '['
          match parseIdentListBracketAux f r2 [] with
          | some (rules, r3) => parseTacticSeqAux f r3 (.simp onlyMode rules :: rev)
          | none => none
        | _ => parseTacticSeqAux f r1 (.simp onlyMode [] :: rev)
      else
        let (ts, r1) := takeTacArgToks f rest []
        parseTacticSeqAux f r1 (.opaqueTactic bs ts :: rev)
    | _ => some (rev.reverse, t :: rest)

-- Recursive-descent surface term parser (fuel-bounded, zero `Lit.str`).
mutual
def parseTermFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | _, [] => none
  | f + 1, ts =>
    match ts with
    | .ident bs :: rest =>
      if bytesEq bs bBy then
        match parseTacticSeqAux f rest [] with
        | some (tacs, r1) => some (.byTacs tacs, r1)
        | none => none
      else if bytesEq bs bFun then
        -- `fun (x : T) => body` or `fun x => body`
        match rest with
        | .sym [40] :: .ident nm :: .sym [58] :: r1 =>
          match parseTermFuel f r1 with
          | none => none
          | some (ty, .sym [41] :: .sym [61, 62] :: r2) =>
            match parseTermFuel f r2 with
            | some (body, r3) => some (.lam nm (some ty) body, r3)
            | none => none
          | _ => none
        | .ident nm :: .sym [61, 62] :: r1 =>
          match parseTermFuel f r1 with
          | some (body, r2) => some (.lam nm none body, r2)
          | none => none
        | _ => none
      else if bytesEq bs bForall then
        -- `forall (x : T), body`
        match rest with
        | .sym [40] :: .ident nm :: .sym [58] :: r1 =>
          match parseTermFuel f r1 with
          | none => none
          | some (ty, .sym [41] :: .sym [44] :: r2) =>
            match parseTermFuel f r2 with
            | some (body, r3) => some (.forallE nm 0 ty body, r3)
            | none => none
          | _ => none
        | _ => none
      else if bytesEq bs bLet then
        -- `let x : T := v; body` or `let x := v; body`
        match rest with
        | .ident nm :: .sym [58] :: r1 =>
          match parseTermFuel f r1 with
          | none => none
          | some (ty, .sym [58, 61] :: r2) =>
            match parseTermFuel f r2 with
            | none => none
            | some (val, r3) =>
              let r4 := match r3 with | .sym [59] :: r' => r' | _ => r3
              match parseTermFuel f r4 with
              | some (body, r5) => some (.letE nm (some ty) val body, r5)
              | none => none
          | _ => none
        | .ident nm :: .sym [58, 61] :: r1 =>
          match parseTermFuel f r1 with
          | none => none
          | some (val, r2) =>
            let r3 := match r2 with | .sym [59] :: r' => r' | _ => r2
            match parseTermFuel f r3 with
            | some (body, r4) => some (.letE nm none val body, r4)
            | none => none
        | _ => none
      else parseArrowFuel f ts
    | _ => parseArrowFuel f ts

def parseArrowFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | f + 1, ts =>
    match parseEqFuel f ts with
    | none => none
    | some (lhs, rest) =>
      match rest with
      | .sym [45, 62] :: r1 => -- '->'
        match parseTermFuel f r1 with
        | some (rhs, r2) => some (.forallE [95] 0 lhs rhs, r2)
        | none => none
      | _ => some (lhs, rest)

def parseEqFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | f + 1, ts =>
    match parseAddFuel f ts with
    | none => none
    | some (lhs, rest) =>
      match rest with
      | .sym [61] :: r1 => -- '='
        match parseAddFuel f r1 with
        | some (rhs, r2) => some (.eq lhs rhs, r2)
        | none => none
      | _ => some (lhs, rest)

def parseAddFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | f + 1, ts =>
    match parseAppFuel f ts with
    | none => none
    | some (lhs, rest) => parseAddTailFuel f lhs rest

def parseAddTailFuel : Nat → STerm → List CTok → Option (STerm × List CTok)
  | 0, acc, rest => some (acc, rest)
  | f + 1, acc, rest =>
    match rest with
    | .sym [43] :: r1 => -- '+'
      match parseAppFuel f r1 with
      | some (rhs, r2) => parseAddTailFuel f (.add acc rhs) r2
      | none => none
    | _ => some (acc, rest)

def parseAppFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | f + 1, ts =>
    match parseAtomFuel f ts with
    | none => none
    | some (hd, rest) => parseAppTailFuel f hd rest

def parseAppTailFuel : Nat → STerm → List CTok → Option (STerm × List CTok)
  | 0, acc, rest => some (acc, rest)
  | _, acc, [] => some (acc, [])
  | f + 1, acc, ts@(t :: _) =>
    -- Stop application spine at delimiters / keywords / operators
    if tokIsSym [41] t || tokIsSym [125] t || tokIsSym [93] t || tokIsSym [44] t ||
       tokIsSym [59] t || tokIsSym [58] t || tokIsSym [58, 61] t || tokIsSym [61] t ||
       tokIsSym [61, 62] t || tokIsSym [45, 62] t || tokIsSym [43] t || tokIsSym [124] t ||
       tokIsIdent bWhere t || tokIsIdent bIn t || isDeclStarterTok t then
      some (acc, ts)
    else
      match parseAtomFuel f ts with
      | none => some (acc, ts)
      | some (arg, r1) => parseAppTailFuel f (.app acc arg) r1

def parseAtomFuel : Nat → List CTok → Option (STerm × List CTok)
  | 0, _ => none
  | _, [] => none
  | f + 1, t :: rest =>
    match t with
    | .num n => some (.natLit n, rest)
    | .ident bs =>
      if bytesEq bs bProp then some (.sort 0, rest)
      else if bytesEq bs bType then
        match rest with
        | .num n :: r1 => some (.sort (n + 1), r1)
        | _ => some (.sort 1, rest)
      else if bytesEq bs bSort then
        match rest with
        | .num n :: r1 => some (.sort n, r1)
        | _ => some (.sort 0, rest)
      else some (.ident bs, rest)
    | .sym [40] => -- '('
      match parseTermFuel f rest with
      | some (e, .sym [41] :: r1) => some (e, r1)
      | _ => none
    | _ => none
end

/-- Parse typed binder groups `(x y : T)` or `{x : T}`. -/
def parseBinderNamesAux : Nat → List CTok → List (List Nat) → Option (List (List Nat) × List CTok)
  | 0, _, _ => none
  | _, [], _ => none
  | f + 1, .ident nm :: rest, rev => parseBinderNamesAux f rest (nm :: rev)
  | _, .sym [58] :: rest, rev =>
    match rev with
    | [] => none
    | _ => some (rev.reverse, rest)
  | _, _, _ => none

def mkBindersForNames (bi : Nat) (ty : STerm) : List (List Nat) → List SBinder
  | [] => []
  | n :: ns => { name := n, bi, ty } :: mkBindersForNames bi ty ns

def parseBindersAux : Nat → List CTok → List SBinder → Option (List SBinder × List CTok)
  | 0, ts, acc => some (acc, ts)
  | f + 1, ts, acc =>
    match ts with
    | .sym [40] :: rest => -- '('
      match parseBinderNamesAux f rest [] with
      | none => none
      | some (nms, r1) =>
        match parseTermFuel f r1 with
        | some (ty, .sym [41] :: r2) =>
          parseBindersAux f r2 (acc ++ mkBindersForNames 0 ty nms)
        | _ => none
    | .sym [123] :: rest => -- '{'
      match parseBinderNamesAux f rest [] with
      | none => none
      | some (nms, r1) =>
        match parseTermFuel f r1 with
        | some (ty, .sym [125] :: r2) =>
          parseBindersAux f r2 (acc ++ mkBindersForNames 1 ty nms)
        | _ => none
    | _ => some (acc, ts)

def parseCtorsAux : Nat → List CTok → List SCtorDecl → Option (List SCtorDecl × List CTok)
  | 0, ts, rev => some (rev.reverse, ts)
  | f + 1, .sym [124] :: .ident cName :: .sym [58] :: rest, rev =>
    match parseTermFuel f rest with
    | some (cTy, r1) => parseCtorsAux f r1 ({ name := cName, ty := cTy } :: rev)
    | none => none
  | _, ts, rev => some (rev.reverse, ts)

def parseFieldsAux : Nat → List CTok → List SFieldDecl → Option (List SFieldDecl × List CTok)
  | 0, ts, rev => some (rev.reverse, ts)
  | _, [], rev => some (rev.reverse, [])
  | f + 1, ts@(t :: _), rev =>
    if isDeclStarterTok t then some (rev.reverse, ts)
    else match ts with
      | .ident fName :: .sym [58] :: rest =>
        match parseTermFuel f rest with
        | some (fTy, r1) => parseFieldsAux f r1 ({ name := fName, ty := fTy } :: rev)
        | none => none
      | _ => some (rev.reverse, ts)

def takeWhereToks : Nat → List CTok → List CTok → List CTok × List CTok
  | 0, ts, rev => (rev.reverse, ts)
  | _, [], rev => (rev.reverse, [])
  | f + 1, t :: rest, rev =>
    if isDeclStarterTok t then (rev.reverse, t :: rest)
    else takeWhereToks f rest (t :: rev)

/-- Parse a complete Lean 4.37 module token stream, validating EVERY `set_option` directive
    against the safe allowlist (`validateSafeOptionBytes`), scoping `set_option ... in` strictly
    to the single immediately following declaration, and extracting module headers, visibility
    modifiers, and `inductive`/`structure`/`def`/`abbrev`/`theorem`/`opaque`/`axiom` decls. -/
def parseModuleToksAux : Nat → List CTok → Bool → Bool → Option Bool → Bool →
    List (Bool × Bool × List Nat) → List (List Nat × COptionVal) → List SDecl →
    Option SModule
  | 0, [], isMod, respT, _, _, imps, opts, decls =>
    some { isModuleFile := isMod, respectTrans := respT,
           imports := imps.reverse, options := opts.reverse, decls := decls.reverse }
  | 0, _ :: _, _, _, _, _, _, _, _ => none
  | _, [], isMod, respT, _, _, imps, opts, decls =>
    some { isModuleFile := isMod, respectTrans := respT,
           imports := imps.reverse, options := opts.reverse, decls := decls.reverse }
  | f + 1, ts, isMod, respT, scopedRespT?, inHdr, imps, opts, decls =>
    match ts with
    | .ident bs :: rest =>
      if bytesEq bs bModule then
        if inHdr then parseModuleToksAux f rest true respT scopedRespT? true imps opts decls
        else none
      else if bytesEq bs bSetOption then
        match rest with
        | .ident key :: valTok :: r1 =>
          match parseOptionValTok? valTok with
          | none => none
          | some ov =>
            if !validateSafeOptionBytes key ov then none
            else
              let isScopedIn : Bool := match r1 with
                | .ident kIn :: _ => bytesEq kIn bIn
                | _ => false
              let r2 := match r1 with
                | .ident kIn :: r' => if bytesEq kIn bIn then r' else r1
                | _ => r1
              let optBool? : Option Bool :=
                if bytesEq key bOptRespTrans then
                  match ov with | .ofBool b => some b | _ => none
                else none
              if isScopedIn then
                let scoped' := match optBool? with | some b => some b | none => scopedRespT?
                parseModuleToksAux f r2 isMod respT scoped' inHdr imps ((key, ov) :: opts) decls
              else
                let respT' := match optBool? with | some b => b | none => respT
                parseModuleToksAux f r2 isMod respT' none inHdr imps ((key, ov) :: opts) decls
        | _ => none
      else if bytesEq bs bImport then
        match rest with
        | .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT none inHdr ((!isMod, true, modNm) :: imps) opts decls
          else
            parseModuleToksAux f (.ident modNm :: r1) isMod respT none inHdr ((!isMod, false, kAll) :: imps) opts decls
        | .ident modNm :: r1 =>
          parseModuleToksAux f r1 isMod respT none inHdr ((!isMod, false, modNm) :: imps) opts decls
        | _ => none
      else if bytesEq bs bPublic then
        match rest with
        | .ident kImp :: .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kImp bImport && bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT none inHdr ((true, true, modNm) :: imps) opts decls
          else none
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT none inHdr ((true, false, modNm) :: imps) opts decls
          else none
        | _ => none
      else if bytesEq bs bMeta then
        match rest with
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT none inHdr ((false, false, modNm) :: imps) opts decls
          else none
        | _ => none
      else if bytesEq bs bPrivate then
        match rest with
        | .ident kImp :: .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kImp bImport && bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT none inHdr ((false, true, modNm) :: imps) opts decls
          else
            parseDeclToks f rest true false false isMod respT (scopedRespT?.getD respT) imps opts decls
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT none inHdr ((false, false, modNm) :: imps) opts decls
          else
            parseDeclToks f rest true false false isMod respT (scopedRespT?.getD respT) imps opts decls
        | _ =>
          parseDeclToks f rest true false false isMod respT (scopedRespT?.getD respT) imps opts decls
      else if bytesEq bs bUnsafe then
        parseDeclToks f rest false true false isMod respT (scopedRespT?.getD respT) imps opts decls
      else if bytesEq bs bPartial then
        parseDeclToks f rest false false true isMod respT (scopedRespT?.getD respT) imps opts decls
      else
        parseDeclToks f ts false false false isMod respT (scopedRespT?.getD respT) imps opts decls
    | _ => none
where
  parseDeclToks (f : Nat) (ts : List CTok) (isPriv isUnsafe isPartial : Bool)
      (isMod respT declRespT : Bool) (imps : List (Bool × Bool × List Nat))
      (opts : List (List Nat × COptionVal)) (decls : List SDecl) : Option SModule :=
    match ts with
    | .ident kw :: .ident dName :: rest =>
      let kind? : Option SDeclKind :=
        if bytesEq kw bDef then some .defn
        else if bytesEq kw bAbbrev then some .abbrev
        else if bytesEq kw bTheorem then some .thm
        else if bytesEq kw bOpaque then some .opaq
        else if bytesEq kw bAxiom then some .axio
        else if bytesEq kw bInductive then some .induct
        else if bytesEq kw bStructure then some .struct
        else if bytesEq kw bClass then some .cls
        else if bytesEq kw bInstance then some .inst
        else none
      match kind? with
      | none => none
      | some kind =>
        match parseBindersAux f rest [] with
        | none => none
        | some (binders, r1) =>
          let retParsed? : Option (Option STerm × List CTok) :=
            match r1 with
            | .sym [58] :: r1' =>
              match parseTermFuel f r1' with
              | some (t, r1'') => some (some t, r1'')
              | none => none -- fail closed on malformed `: <type>`!
            | _ => some (none, r1)
          match retParsed? with
          | none => none
          | some (retTy?, r2) =>
            match kind with
            | .induct =>
              match r2 with
              | .ident kW :: r3 =>
                if bytesEq kW bWhere then
                  match parseCtorsAux f r3 [] with
                  | some (ctors, r4) =>
                    let d : SDecl := {
                      kind, isPrivate := isPriv, isUnsafe, isPartial, respectTrans := declRespT,
                      name := dName, binders, retType? := retTy?, body? := none,
                      ctors, fields := [], whereToks := []
                    }
                    parseModuleToksAux f r4 isMod respT none false imps opts (d :: decls)
                  | none => none
                else none
              | _ => none
            | .struct | .cls =>
              match r2 with
              | .ident kW :: r3 =>
                if bytesEq kW bWhere then
                  match parseFieldsAux f r3 [] with
                  | some (fields, r4) =>
                    let d : SDecl := {
                      kind, isPrivate := isPriv, isUnsafe, isPartial, respectTrans := declRespT,
                      name := dName, binders, retType? := retTy?, body? := none,
                      ctors := [], fields, whereToks := []
                    }
                    parseModuleToksAux f r4 isMod respT none false imps opts (d :: decls)
                  | none => none
                else none
              | _ => none
            | .axio =>
              let d : SDecl := {
                kind, isPrivate := isPriv, isUnsafe, isPartial, respectTrans := declRespT,
                name := dName, binders, retType? := retTy?, body? := none,
                ctors := [], fields := [], whereToks := []
              }
              parseModuleToksAux f r2 isMod respT none false imps opts (d :: decls)
            | _ =>
              match r2 with
              | .sym [58, 61] :: r3 => -- ':='
                match parseTermFuel f r3 with
                | none => none
                | some (body, r4) =>
                  let (wToks, r5) := match r4 with
                    | .ident kW :: r4' =>
                      if bytesEq kW bWhere then takeWhereToks f r4' [] else ([], r4)
                    | _ => ([], r4)
                  let d : SDecl := {
                    kind, isPrivate := isPriv, isUnsafe, isPartial, respectTrans := declRespT,
                    name := dName, binders, retType? := retTy?, body? := some body,
                    ctors := [], fields := [], whereToks := wToks
                  }
                  parseModuleToksAux f r5 isMod respT none false imps opts (d :: decls)
              | _ => none
    | _ => none

/-- Scan ALL tokens anywhere in the module for `set_option` (blocking options hidden inside tactics/`where`!). -/
def scanAllTokensSetOptions : List CTok → Bool
  | [] => true
  | .ident bs :: rest =>
    if bytesEq bs bSetOption then
      match rest with
      | .ident key :: valTok :: r2 =>
        match parseOptionValTok? valTok with
        | some ov => validateSafeOptionBytes key ov && scanAllTokensSetOptions r2
        | none => false
      | _ => false
    else scanAllTokensSetOptions rest
  | _ :: rest => scanAllTokensSetOptions rest

def parseCircuitModule (srcBytes : List Nat) : Option SModule :=
  if !checkNoBannedAutoImplicitRawBytes srcBytes then none
  else match lexSourceBytes srcBytes with
  | none => none
  | some toks =>
    if !scanAllTokensSetOptions toks then none
    else parseModuleToksAux (toks.length + 16) toks false true none true [] [] []

/-- Domain tag `"ix/elab/stx/v2\x00\x00"` (16 bytes) for `parseOnly` AST commitment. -/
def domStxV2 : List Nat := [105, 120, 47, 101, 108, 97, 98, 47, 115, 116, 120, 47, 118, 50, 0, 0]

def encodeSDeclKindByte : SDeclKind → UInt8
  | .defn => 0 | .abbrev => 1 | .thm => 2 | .opaq => 3 | .axio => 4
  | .induct => 5 | .struct => 6 | .cls => 7 | .inst => 8

def encodeCOptionValCanon : COptionVal → ByteArray
  | .ofBool b => (ByteArray.empty.push 0).push (if b then 1 else 0)
  | .ofNat n => pushU64LEBytes (ByteArray.empty.push 1) n
  | .ofBytes bs => pushLenBytesLE (ByteArray.empty.push 2) (listNatToByteArray bs)

def encodeBytesListCanonAux : List (List Nat) → ByteArray → ByteArray
  | [], acc => acc
  | bs :: rest, acc => encodeBytesListCanonAux rest (pushLenBytesLE acc (listNatToByteArray bs))

def encodeBytesListCanon (xs : List (List Nat)) : ByteArray :=
  encodeBytesListCanonAux xs (pushU64LEBytes ByteArray.empty xs.length)

def encodeCTokCanon : CTok → ByteArray
  | .ident bs => pushLenBytesLE (ByteArray.empty.push 0) (listNatToByteArray bs)
  | .num n => pushU64LEBytes (ByteArray.empty.push 1) n
  | .strLit bs => pushLenBytesLE (ByteArray.empty.push 2) (listNatToByteArray bs)
  | .sym bs => pushLenBytesLE (ByteArray.empty.push 3) (listNatToByteArray bs)

def encodeCTokListCanonAux : List CTok → ByteArray → ByteArray
  | [], acc => acc
  | t :: rest, acc => encodeCTokListCanonAux rest (baAppend acc (encodeCTokCanon t))

def encodeCTokListCanon (ts : List CTok) : ByteArray :=
  encodeCTokListCanonAux ts (pushU64LEBytes ByteArray.empty ts.length)

def encodeCTacCanon : CTac → ByteArray
  | .rfl => ByteArray.empty.push 0
  | .trivial => ByteArray.empty.push 1
  | .intro ns => baAppend (ByteArray.empty.push 2) (encodeBytesListCanon ns)
  | .exact ts => baAppend (ByteArray.empty.push 3) (encodeCTokListCanon ts)
  | .assumption => ByteArray.empty.push 4
  | .simp onlyMode rs =>
    baAppend ((ByteArray.empty.push 5).push (if onlyMode then 1 else 0)) (encodeBytesListCanon rs)
  | .done => ByteArray.empty.push 6
  | .opaqueTactic head ts =>
    baAppend (pushLenBytesLE (ByteArray.empty.push 7) (listNatToByteArray head)) (encodeCTokListCanon ts)

def encodeCTacListCanonAux : List CTac → ByteArray → ByteArray
  | [], acc => acc
  | t :: rest, acc => encodeCTacListCanonAux rest (baAppend acc (encodeCTacCanon t))

def encodeCTacListCanon (ts : List CTac) : ByteArray :=
  encodeCTacListCanonAux ts (pushU64LEBytes ByteArray.empty ts.length)

def encodeSTermCanon : STerm → ByteArray
  | .ident bs => pushLenBytesLE (ByteArray.empty.push 0) (listNatToByteArray bs)
  | .natLit n => pushU64LEBytes (ByteArray.empty.push 1) n
  | .sort u => pushU64LEBytes (ByteArray.empty.push 2) u
  | .app fn arg => baAppend (baAppend (ByteArray.empty.push 3) (encodeSTermCanon fn)) (encodeSTermCanon arg)
  | .lam nm ty? body =>
    let b0 := pushLenBytesLE (ByteArray.empty.push 4) (listNatToByteArray nm)
    let b1 := match ty? with
      | none => b0.push 0
      | some t => baAppend (b0.push 1) (encodeSTermCanon t)
    baAppend b1 (encodeSTermCanon body)
  | .forallE nm bi ty body =>
    let b0 := pushU64LEBytes (pushLenBytesLE (ByteArray.empty.push 5) (listNatToByteArray nm)) bi
    baAppend (baAppend b0 (encodeSTermCanon ty)) (encodeSTermCanon body)
  | .letE nm ty? val body =>
    let b0 := pushLenBytesLE (ByteArray.empty.push 6) (listNatToByteArray nm)
    let b1 := match ty? with
      | none => b0.push 0
      | some t => baAppend (b0.push 1) (encodeSTermCanon t)
    baAppend (baAppend b1 (encodeSTermCanon val)) (encodeSTermCanon body)
  | .eq lhs rhs => baAppend (baAppend (ByteArray.empty.push 7) (encodeSTermCanon lhs)) (encodeSTermCanon rhs)
  | .add lhs rhs => baAppend (baAppend (ByteArray.empty.push 8) (encodeSTermCanon lhs)) (encodeSTermCanon rhs)
  | .proj base fld =>
    pushLenBytesLE (baAppend (ByteArray.empty.push 9) (encodeSTermCanon base)) (listNatToByteArray fld)
  | .byTacs tacs => baAppend (ByteArray.empty.push 10) (encodeCTacListCanon tacs)

def encodeSBinderListCanonAux : List SBinder → ByteArray → ByteArray
  | [], acc => acc
  | b :: rest, acc =>
    let b0 := pushU64LEBytes (pushLenBytesLE acc (listNatToByteArray b.name)) b.bi
    encodeSBinderListCanonAux rest (baAppend b0 (encodeSTermCanon b.ty))

def encodeSCtorListCanonAux : List SCtorDecl → ByteArray → ByteArray
  | [], acc => acc
  | c :: rest, acc =>
    let b0 := pushLenBytesLE acc (listNatToByteArray c.name)
    encodeSCtorListCanonAux rest (baAppend b0 (encodeSTermCanon c.ty))

def encodeSFieldListCanonAux : List SFieldDecl → ByteArray → ByteArray
  | [], acc => acc
  | f :: rest, acc =>
    let b0 := pushLenBytesLE acc (listNatToByteArray f.name)
    encodeSFieldListCanonAux rest (baAppend b0 (encodeSTermCanon f.ty))

/-- Full canonical serialization of an `SDecl` AST (all metadata, binders, types, bodies,
    ctors, fields, and `whereToks`, fixing P1-1 header-only commitment). -/
def encodeSDeclCanon (d : SDecl) : ByteArray :=
  let b0 := ((((ByteArray.empty.push (encodeSDeclKindByte d.kind)).push
    (if d.isPrivate then 1 else 0)).push
    (if d.isUnsafe then 1 else 0)).push
    (if d.isPartial then 1 else 0)).push
    (if d.respectTrans then 1 else 0)
  let b1 := pushLenBytesLE b0 (listNatToByteArray d.name)
  let b2 := encodeSBinderListCanonAux d.binders (pushU64LEBytes b1 d.binders.length)
  let b3 := match d.retType? with
    | none => b2.push 0
    | some t => baAppend (b2.push 1) (encodeSTermCanon t)
  let b4 := match d.body? with
    | none => b3.push 0
    | some t => baAppend (b3.push 1) (encodeSTermCanon t)
  let b5 := encodeSCtorListCanonAux d.ctors (pushU64LEBytes b4 d.ctors.length)
  let b6 := encodeSFieldListCanonAux d.fields (pushU64LEBytes b5 d.fields.length)
  baAppend b6 (encodeCTokListCanon d.whereToks)

def encodeSImportListCanonAux : List (Bool × Bool × List Nat) → ByteArray → ByteArray
  | [], acc => acc
  | (isExp, isAll, nm) :: rest, acc =>
    let b0 := (acc.push (if isExp then 1 else 0)).push (if isAll then 1 else 0)
    encodeSImportListCanonAux rest (pushLenBytesLE b0 (listNatToByteArray nm))

def encodeSOptionListCanonAux : List (List Nat × COptionVal) → ByteArray → ByteArray
  | [], acc => acc
  | (nm, v) :: rest, acc =>
    let b0 := pushLenBytesLE acc (listNatToByteArray nm)
    encodeSOptionListCanonAux rest (baAppend b0 (encodeCOptionValCanon v))

def encodeSModuleDeclsCanonAux : List SDecl → ByteArray → ByteArray
  | [], acc => acc
  | d :: rest, acc => encodeSModuleDeclsCanonAux rest (baAppend acc (encodeSDeclCanon d))

/-- Deterministic canonical `B2M16` commitment over a complete parsed `SModule` AST (for `kind = 0`),
    serializing full options, imports, and declaration ASTs (types, bodies, ctors, fields, tokens). -/
def computeParsedModuleAddr (m : SModule) : ByteArray :=
  let hdr := (ByteArray.empty.push (if m.isModuleFile then 1 else 0)).push
    (if m.respectTrans then 1 else 0)
  let b1 := encodeSImportListCanonAux m.imports (pushU64LEBytes hdr m.imports.length)
  let b2 := encodeSOptionListCanonAux m.options (pushU64LEBytes b1 m.options.length)
  let b3 := encodeSModuleDeclsCanonAux m.decls (pushU64LEBytes b2 m.decls.length)
  hashDomainBytes domStxV2 b3

/-! ## Section 8: `MetaCore` v2 Engine (`cWhnfV2`, `cInferTypeV2`, `cIsDefEqV2`) + `SimpV2` -/

/-- De Bruijn lift (`liftLooseBVars`). -/
def cLiftBVars (delta cutoff : Nat) : CExpr → CExpr
  | .bvar i => if Nat.ble cutoff i then .bvar (i + delta) else .bvar i
  | .app f a => .app (cLiftBVars delta cutoff f) (cLiftBVars delta cutoff a)
  | .lam n bi t b => .lam n bi (cLiftBVars delta cutoff t) (cLiftBVars delta (cutoff + 1) b)
  | .forallE n bi t b => .forallE n bi (cLiftBVars delta cutoff t) (cLiftBVars delta (cutoff + 1) b)
  | .letE n nd t v b =>
    .letE n nd (cLiftBVars delta cutoff t) (cLiftBVars delta cutoff v) (cLiftBVars delta (cutoff + 1) b)
  | .proj s i e => .proj s i (cLiftBVars delta cutoff e)
  | e => e

/-- De Bruijn single-variable substitution (`instantiate1`). -/
def cInst1At (depth : Nat) (arg : CExpr) : CExpr → CExpr
  | .bvar i =>
    if Nat.beq i depth then cLiftBVars depth 0 arg
    else if Nat.blt depth i then .bvar (i - 1)
    else .bvar i
  | .app f a => .app (cInst1At depth arg f) (cInst1At depth arg a)
  | .lam n bi t b => .lam n bi (cInst1At depth arg t) (cInst1At (depth + 1) arg b)
  | .forallE n bi t b => .forallE n bi (cInst1At depth arg t) (cInst1At (depth + 1) arg b)
  | .letE n nd t v b =>
    .letE n nd (cInst1At depth arg t) (cInst1At depth arg v) (cInst1At (depth + 1) arg b)
  | .proj s i e => .proj s i (cInst1At depth arg e)
  | e => e

def cInstantiate1 (body arg : CExpr) : CExpr := cInst1At 0 arg body

/-- Abstract free variable `fvId` into `.bvar depth`. -/
def cAbstractFVarAt (fvId depth : Nat) : CExpr → CExpr
  | .fvar id => if Nat.beq id fvId then .bvar depth else .fvar id
  | .app f a => .app (cAbstractFVarAt fvId depth f) (cAbstractFVarAt fvId depth a)
  | .lam n bi t b => .lam n bi (cAbstractFVarAt fvId depth t) (cAbstractFVarAt fvId (depth + 1) b)
  | .forallE n bi t b => .forallE n bi (cAbstractFVarAt fvId depth t) (cAbstractFVarAt fvId (depth + 1) b)
  | .letE n nd t v b =>
    .letE n nd (cAbstractFVarAt fvId depth t) (cAbstractFVarAt fvId depth v)
      (cAbstractFVarAt fvId (depth + 1) b)
  | .proj s i e => .proj s i (cAbstractFVarAt fvId depth e)
  | e => e

def cAbstractFVar (fvId : Nat) (e : CExpr) : CExpr := cAbstractFVarAt fvId 0 e

def cAppSpineAux : CExpr → List CExpr → CExpr × List CExpr
  | .app f a, acc => cAppSpineAux f (a :: acc)
  | e, acc => (e, acc)

def cAppSpine (e : CExpr) : CExpr × List CExpr := cAppSpineAux e []

def cMkAppList : CExpr → List CExpr → CExpr
  | fn, [] => fn
  | fn, a :: as => cMkAppList (.app fn a) as

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Declaration transparency/reducibility & kind in `CEnv`. -/
inductive CConstKind where
  | axio
  | defn (reducible : Bool) (height : Nat)
  | thm
  | opaq
  | induct (numParams : Nat) (ctors : List CName)
  | ctor (indNm : CName) (numParams : Nat) (numFields : Nat)
  | recr (indNm : CName)
  deriving Inhabited

structure CConstEntry where
  name      : CName
  kind      : CConstKind
  isPrivate : Bool
  levelParams : List CName
  type      : CExpr
  value?    : Option CExpr
  deriving Inhabited

structure CStructMeta where
  structNm  : CName
  ctorNm    : CName
  numParams : Nat
  fields    : List (List Nat × CExpr)
  deriving Inhabited

/-- Pure environment backed by `Array` (O(1) Perceus/FBIP push via `MutSlice`!). -/
structure CEnv where
  consts  : Array CConstEntry := #[]
  structs : Array CStructMeta := #[]
  deriving Inhabited

def cEnvFindAux (cs : Array CConstEntry) (nm : CName) : Nat → Option CConstEntry
  | 0 => none
  | k + 1 =>
    if h : k < cs.size then
      let e := cs[k]
      if cNameEq e.name nm then some e else cEnvFindAux cs nm k
    else none

def cEnvFind? (env : CEnv) (nm : CName) : Option CConstEntry :=
  cEnvFindAux env.consts nm env.consts.size

def cEnvAdd (env : CEnv) (e : CConstEntry) : CEnv :=
  { env with consts := env.consts.push e }

/-- Fail-closed constant insertion rejecting any duplicate / shadowing constant name! -/
def cEnvAdd? (env : CEnv) (e : CConstEntry) : Option CEnv :=
  match cEnvFind? env e.name with
  | some _ => none
  | none => some { env with consts := env.consts.push e }

def cEnvFindStructAux (ss : Array CStructMeta) (nm : CName) : Nat → Option CStructMeta
  | 0 => none
  | k + 1 =>
    if h : k < ss.size then
      let s := ss[k]
      if cNameEq s.structNm nm then some s else cEnvFindStructAux ss nm k
    else none

def cEnvFindStruct? (env : CEnv) (nm : CName) : Option CStructMeta :=
  cEnvFindStructAux env.structs nm env.structs.size

/-- Fail-closed struct metadata insertion rejecting duplicate struct names! -/
def cEnvAddStruct? (env : CEnv) (sm : CStructMeta) : Option CEnv :=
  match cEnvFindStruct? env sm.structNm with
  | some _ => none
  | none => some { env with structs := env.structs.push sm }

/-- Local context entry `(fvarId, name, type, value?)`. -/
structure CLocalDecl where
  fvarId : Nat
  name   : List Nat
  type   : CExpr
  val?   : Option CExpr := none
  deriving Inhabited

def lctxFindById? (id : Nat) : List CLocalDecl → Option CLocalDecl
  | [] => none
  | d :: rest => if Nat.beq d.fvarId id then some d else lctxFindById? id rest

def lctxFindByName? (nm : List Nat) : List CLocalDecl → Option CLocalDecl
  | [] => none
  | d :: rest => if bytesEq d.name nm then some d else lctxFindByName? nm rest

/-- `MetaCore` v2 configuration (`TransparencyMode`: 0=none, 1=reducible, 2=default, 3=all). -/
structure CMetaConfig where
  transparency        : Nat  := 2
  respectTransparency : Bool := true
  deriving Inhabited

/-- Transparency gate honoring `cfg.transparency` and `cfg.respectTransparency`
    (never unfolds `.thm`, `.opaq`, `.axio`, `.induct`, `.ctor`, or `.recr`!). -/
def canUnfoldConst (cfg : CMetaConfig) (c : CConstEntry) : Bool :=
  match c.kind with
  | .defn isRed _ =>
    if Nat.beq cfg.transparency 0 then false
    else if Nat.beq cfg.transparency 1 then isRed || !cfg.respectTransparency
    else true
  | _ => false

def constDeltaHeight (c : CConstEntry) : Nat :=
  match c.kind with
  | .defn true _ => 1000000
  | .defn false h => h
  | _ => 0

def evalNatExpr? : CExpr → Option Nat
  | .natLit n => some n
  | .const nm us => if us.isEmpty && cNameEq nm (mkCStr2 bNat bZero) then some 0 else none
  | .app (.const nm us) a =>
    if us.isEmpty && cNameEq nm (mkCStr2 bNat bSucc) then
      match evalNatExpr? a with
      | some k => some (k + 1)
      | none => none
    else none
  | _ => none

def cSubstLevelParamLookup (nm : CName) : List CName → List CLevel → CLevel
  | p :: ps, u :: us => if cNameEq p nm then u else cSubstLevelParamLookup nm ps us
  | _, _ => .param nm

def cSubstLevel (ps : List CName) (us : List CLevel) : CLevel → CLevel
  | .zero => .zero
  | .succ a => .succ (cSubstLevel ps us a)
  | .max a b => .max (cSubstLevel ps us a) (cSubstLevel ps us b)
  | .imax a b => .imax (cSubstLevel ps us a) (cSubstLevel ps us b)
  | .param nm => cSubstLevelParamLookup nm ps us

def cSubstLevelExpr (ps : List CName) (us : List CLevel) : CExpr → CExpr
  | .sort u => .sort (cSubstLevel ps us u)
  | .const nm ls => .const nm (ls.map (cSubstLevel ps us))
  | .app f a => .app (cSubstLevelExpr ps us f) (cSubstLevelExpr ps us a)
  | .lam n bi t b => .lam n bi (cSubstLevelExpr ps us t) (cSubstLevelExpr ps us b)
  | .forallE n bi t b => .forallE n bi (cSubstLevelExpr ps us t) (cSubstLevelExpr ps us b)
  | .letE n nd t v b =>
    .letE n nd (cSubstLevelExpr ps us t) (cSubstLevelExpr ps us v) (cSubstLevelExpr ps us b)
  | .proj s i e => .proj s i (cSubstLevelExpr ps us e)
  | e => e

def cNameListEq : List CName → List CName → Bool
  | [], [] => true
  | x :: xs, y :: ys => cNameEq x y && cNameListEq xs ys
  | _, _ => false

def cConstKindEq : CConstKind → CConstKind → Bool
  | .axio, .axio => true
  | .defn r1 h1, .defn r2 h2 => (r1 == r2) && Nat.beq h1 h2
  | .thm, .thm => true
  | .opaq, .opaq => true
  | .induct p1 cs1, .induct p2 cs2 => Nat.beq p1 p2 && cNameListEq cs1 cs2
  | .ctor i1 p1 f1, .ctor i2 p2 f2 => cNameEq i1 i2 && Nat.beq p1 p2 && Nat.beq f1 f2
  | .recr i1, .recr i2 => cNameEq i1 i2
  | _, _ => false

def isExactConstEntryMatch (ce ref : CConstEntry) : Bool :=
  cNameEq ce.name ref.name &&
  cConstKindEq ce.kind ref.kind &&
  (ce.isPrivate == ref.isPrivate) &&
  cNameListEq ce.levelParams ref.levelParams &&
  cExprEq ce.type ref.type &&
  (match ce.value?, ref.value? with
   | none, none => true
   | some v1, some v2 => cExprEq v1 v2
   | _, _ => false)

/-- Canonical prelude `Nat` inductive declaration (`Nat : Type 0`, 0 params, `[Nat.zero, Nat.succ]`). -/
def preludeNatEntry : CConstEntry :=
  { name := mkCSimple bNat, kind := .induct 0 [mkCStr2 bNat bZero, mkCStr2 bNat bSucc],
    isPrivate := false, levelParams := [], type := .sort (.succ .zero), value? := none }

/-- Canonical prelude `Nat.zero : Nat` constructor declaration. -/
def preludeNatZeroEntry : CConstEntry :=
  { name := mkCStr2 bNat bZero, kind := .ctor (mkCSimple bNat) 0 0,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bNat) [], value? := none }

/-- Canonical prelude `Nat.succ : Nat → Nat` constructor declaration. -/
def preludeNatSuccEntry : CConstEntry :=
  let cNat := CExpr.const (mkCSimple bNat) []
  { name := mkCStr2 bNat bSucc, kind := .ctor (mkCSimple bNat) 0 1,
    isPrivate := false, levelParams := [], type := .forallE (mkCSimple [95]) 0 cNat cNat, value? := none }

/-- Exact trusted prelude `Nat.add : Nat → Nat → Nat` declaration. -/
def preludeNatAddEntry : CConstEntry :=
  let cNat := CExpr.const (mkCSimple bNat) []
  let nUnder := mkCSimple [95]
  { name := mkCStr2 bNat bAdd, kind := .axio, isPrivate := false, levelParams := [],
    type := .forallE nUnder 0 cNat (.forallE nUnder 0 cNat cNat), value? := none }

/-- True iff `env` defines the exact canonical prelude `Nat : Type 0` inductive type. -/
def hasCanonicalNatType (env : CEnv) : Bool :=
  match cEnvFind? env (mkCSimple bNat) with
  | some ce => isExactConstEntryMatch ce preludeNatEntry
  | none => false

/-- True iff `env` defines the exact canonical prelude `Nat`, `Nat.zero`, and `Nat.succ`
    (P0-2 gate preventing `.natLit` / `evalNatExpr?` spoofing when `seedPrelude = false`!). -/
def hasCanonicalNatCtors (env : CEnv) : Bool :=
  hasCanonicalNatType env &&
  (match cEnvFind? env (mkCStr2 bNat bZero) with
   | some ce => isExactConstEntryMatch ce preludeNatZeroEntry
   | none => false) &&
  (match cEnvFind? env (mkCStr2 bNat bSucc) with
   | some ce => isExactConstEntryMatch ce preludeNatSuccEntry
   | none => false)

/-- True iff `env` defines the exact canonical prelude `Nat`, `Nat.zero`, `Nat.succ`, and `Nat.add`
    (P0-2 gate preventing `Nat.add` reduction when `seedPrelude = false`!). -/
def hasCanonicalNatAdd (env : CEnv) : Bool :=
  hasCanonicalNatCtors env &&
  (match cEnvFind? env (mkCStr2 bNat bAdd) with
   | some ce => isExactConstEntryMatch ce preludeNatAddEntry
   | none => false)

/-- True iff universe level `u` normalizes to `Sort 0` (`Prop`). -/
def isPropSort (u : CLevel) : Bool :=
  match cLevelNorm 16 u with
  | .zero => true
  | _ => false

/-- Sound conservative universe-level ordering `u ≤ v` (used to enforce predicativity
    `argSort ≤ indSort` on non-`Prop` inductive/structure declarations!). -/
def cLevelLeNorm : Nat → CLevel → CLevel → Bool
  | 0, u, v => cLevelEq u v
  | f + 1, u, v =>
    if cLevelEq u v then true
    else match u, v with
    | .zero, _ => true
    | .succ a, .succ b => cLevelLeNorm f a b
    | .max a b, c => cLevelLeNorm f a c && cLevelLeNorm f b c
    | a, .max b c => cLevelLeNorm f a b || cLevelLeNorm f a c
    | a, .succ b => cLevelLeNorm f a b
    | _, _ => false

def cLevelLe (u v : CLevel) : Bool :=
  cLevelLeNorm 32 (cLevelNorm 16 u) (cLevelNorm 16 v)

/-- `MetaCore` v2 weak-head normal form (`cWhnfV2`):
    β, ζ, ζ-δ (local let), δ (transparency-gated + level-instantiated),
    structure `.proj`, and canonical-prelude-gated `Nat.add` reduction! -/
def cWhnfV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) : Nat → CExpr → CExpr
  | 0, e => e
  | f + 1, e =>
    match e with
    | .letE _ _ _ val body => cWhnfV2 env lctx cfg f (cInstantiate1 body val)
    | .fvar id =>
      match lctxFindById? id lctx with
      | some d =>
        match d.val? with
        | some v => cWhnfV2 env lctx cfg f v
        | none => e
      | none => e
    | .proj sNm idx s =>
      let sW := cWhnfV2 env lctx cfg f s
      let (hd, args) := cAppSpine sW
      match hd, cEnvFindStruct? env sNm with
      | .const cNm _, some sm =>
        if cNameEq cNm sm.ctorNm then
          match listGetOpt args (sm.numParams + idx) with
          | some fieldVal => cWhnfV2 env lctx cfg f fieldVal
          | none => .proj sNm idx sW
        else .proj sNm idx sW
      | _, _ => .proj sNm idx sW
    | .app .. =>
      let (hd, args) := cAppSpine e
      let hdW := cWhnfV2 env lctx cfg f hd
      match hdW, args with
      | .lam _ _ _ body, a :: rest =>
        cWhnfV2 env lctx cfg f (cMkAppList (cInstantiate1 body a) rest)
      | .const nm us, [a, b] =>
        if cNameEq nm (mkCStr2 bNat bAdd) && us.isEmpty && hasCanonicalNatAdd env then
          let aW := cWhnfV2 env lctx cfg f a
          let bW := cWhnfV2 env lctx cfg f b
          match evalNatExpr? aW, evalNatExpr? bW with
          | some na, some nb => .natLit (na + nb)
          | _, _ =>
            match evalNatExpr? bW with
            | some 0 => aW
            | _ =>
              match evalNatExpr? aW with
              | some 0 => bW
              | _ => .app (.app hdW aW) bW
        else
          match cEnvFind? env nm with
          | some ce =>
            if canUnfoldConst cfg ce && Nat.beq us.length ce.levelParams.length then
              match ce.value? with
              | some v => cWhnfV2 env lctx cfg f (cMkAppList (cSubstLevelExpr ce.levelParams us v) args)
              | none => cMkAppList hdW args
            else cMkAppList hdW args
          | none => cMkAppList hdW args
      | .const nm us, _ =>
        match cEnvFind? env nm with
        | some ce =>
          if canUnfoldConst cfg ce && Nat.beq us.length ce.levelParams.length then
            match ce.value? with
            | some v => cWhnfV2 env lctx cfg f (cMkAppList (cSubstLevelExpr ce.levelParams us v) args)
            | none => cMkAppList hdW args
          else cMkAppList hdW args
        | none => cMkAppList hdW args
      | _, _ => cMkAppList hdW args
    | .const nm us =>
      match cEnvFind? env nm with
      | some ce =>
        if canUnfoldConst cfg ce && Nat.beq us.length ce.levelParams.length then
          match ce.value? with
          | some v => cWhnfV2 env lctx cfg f (cSubstLevelExpr ce.levelParams us v)
          | none => e
        else e
      | none => e
    | _ => e

/-- Abstract a stack of free-variable IDs `[fv_0, fv_1, ...]` (innermost first) into
    `.bvar depth`, `.bvar (depth + 1)`, ... -/
def cAbstractFVarStack (depth : Nat) : List Nat → CExpr → CExpr
  | [], e => e
  | fv :: rest, e => cAbstractFVarStack (depth + 1) rest (cAbstractFVarAt fv depth e)

/-- Instantiate a list of closed arguments `[a_0, a_1, ...]` (innermost `.bvar 0` first). -/
def cInstantiateRevList : List CExpr → CExpr → CExpr
  | [], e => e
  | a :: rest, e => cInstantiateRevList rest (cInstantiate1 e a)

/-- Build `[.proj sNm (idx-1) s, ..., .proj sNm 0 s]` (innermost field first). -/
def mkPriorProjsRevAux (sNm : CName) (s : CExpr) : Nat → Nat → List CExpr → List CExpr
  | 0, _, acc => acc
  | r + 1, i, acc => mkPriorProjsRevAux sNm s r (i + 1) (.proj sNm i s :: acc)

-- Mutually recursive fail-closed `MetaCore` v2 kernel typechecker (`cInferTypeV2`),
-- structure projection field-type checker with `Prop` large-elimination guard (`cProjFieldType`),
-- strict `Prop` sort verifier (`cIsPropTypeV2`), and definitional equality (`cIsDefEqV2`),
-- structurally decreasing on `Nat` fuel (ZERO `WellFounded.fix`, ZERO hardcoded `nextFv`!).
mutual
/-- Compute the exact instantiated field type of `.proj sNm idx s` from `s`'s inferred type `sTy`,
    enforcing **P0-1** (`Prop` structures cannot large-eliminate into non-`Prop` field types!). -/
def cProjFieldType (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CName → Nat → CExpr → CExpr → Option CExpr
  | 0, _, _, _, _ => none
  | f + 1, sNm, idx, s, sTy =>
    match cEnvFindStruct? env sNm with
    | none => none
    | some sm =>
      match listGetOpt sm.fields idx with
      | none => none
      | some (_, fieldTy) =>
        match cAppSpine (cWhnfV2 env lctx cfg f sTy) with
        | (.const hdNm us, args) =>
          if !cNameEq hdNm sm.structNm || !Nat.beq args.length sm.numParams then none
          else match cEnvFind? env sm.structNm with
          | none => none
          | some indCe =>
            if !Nat.beq us.length indCe.levelParams.length then none
            else
              let fieldTyLvl := cSubstLevelExpr indCe.levelParams us fieldTy
              let priorRev := mkPriorProjsRevAux sNm s idx 0 []
              let instTy := cInstantiateRevList (priorRev ++ args.reverse) fieldTyLvl
              if cHasLooseBVars instTy then none
              else
                -- P0-1 & P2-1 FAIL-CLOSED Prop large-elimination guard:
                -- infer sorts of BOTH `sTy` and `instTy` explicitly (fails closed on fuel exhaustion!)
                match cInferTypeV2 env lctx cfg nextFv f sTy with
                | none => none
                | some sSortTy =>
                  match cWhnfV2 env lctx cfg f sSortTy with
                  | .sort su =>
                    match cInferTypeV2 env lctx cfg nextFv f instTy with
                    | none => none
                    | some fSortTy =>
                      match cWhnfV2 env lctx cfg f fSortTy with
                      | .sort fu =>
                        if !isPropSort (cLevelNorm 16 su) || isPropSort (cLevelNorm 16 fu) then
                          some instTy
                        else none
                      | _ => none
                  | _ => none
        | _ => none

/-- Fail-closed `MetaCore` v2 typechecker verifying EVERY constructor:
    - `.natLit`: requires exact canonical prelude `Nat`/`Nat.zero`/`Nat.succ` (P0-2!).
    - `.const`: exact level-param arity match + level substitution.
    - `.app`: infers `fnTy`, checks `fnTy` WHNFs to `.forallE _ _ dom body`, infers `argTy`,
      AND enforces `cIsDefEqV2 ... argTy dom`!
    - `.lam`: enforces `ty : Sort u` and infers body type under extended `lctx`.
    - `.forallE`: enforces `ty : Sort u1` and `body : Sort u2`.
    - `.letE`: enforces `ty : Sort u`, infers `valTy`, enforces `cIsDefEqV2 ... valTy ty`,
      and infers body type under let-extended `lctx`.
    - `.proj`: infers `sTy` and invokes `cProjFieldType` (checking struct, params, level arity,
      dependent field substitution, AND blocking non-`Prop` projection from `Prop`!). -/
def cInferTypeV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CExpr → Option CExpr
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .bvar _ => none
    | .fvar id => (lctxFindById? id lctx).map (·.type)
    | .sort u => some (.sort (.succ u))
    | .natLit _ =>
      if hasCanonicalNatCtors env then some (.const (mkCSimple bNat) [])
      else none
    | .const nm us =>
      match cEnvFind? env nm with
      | none => none
      | some ce =>
        if Nat.beq us.length ce.levelParams.length then
          some (cSubstLevelExpr ce.levelParams us ce.type)
        else none
    | .app fn arg =>
      match cInferTypeV2 env lctx cfg nextFv f fn with
      | none => none
      | some fnTy =>
        match cWhnfV2 env lctx cfg f fnTy with
        | .forallE _ _ dom body =>
          match cInferTypeV2 env lctx cfg nextFv f arg with
          | none => none
          | some argTy =>
            if cIsDefEqV2 env lctx cfg nextFv f argTy dom then
              some (cInstantiate1 body arg)
            else none
        | _ => none
    | .lam nm bi ty body =>
      match cInferTypeV2 env lctx cfg nextFv f ty with
      | none => none
      | some tySort =>
        match cWhnfV2 env lctx cfg f tySort with
        | .sort _ =>
          let fv : CLocalDecl := { fvarId := nextFv, name := [], type := ty }
          let bodyInst := cInstantiate1 body (.fvar nextFv)
          match cInferTypeV2 env (fv :: lctx) cfg (nextFv + 1) f bodyInst with
          | some bodyTy => some (.forallE nm bi ty (cAbstractFVar nextFv bodyTy))
          | none => none
        | _ => none
    | .forallE _ _ ty body =>
      match cInferTypeV2 env lctx cfg nextFv f ty with
      | none => none
      | some tySort =>
        match cWhnfV2 env lctx cfg f tySort with
        | .sort u1 =>
          let fv : CLocalDecl := { fvarId := nextFv, name := [], type := ty }
          let bodyInst := cInstantiate1 body (.fvar nextFv)
          match cInferTypeV2 env (fv :: lctx) cfg (nextFv + 1) f bodyInst with
          | none => none
          | some bSort =>
            match cWhnfV2 env lctx cfg f bSort with
            | .sort u2 => some (.sort (cLevelNorm 16 (.imax u1 u2)))
            | _ => none
        | _ => none
    | .letE _ _ ty val body =>
      match cInferTypeV2 env lctx cfg nextFv f ty with
      | none => none
      | some tySort =>
        match cWhnfV2 env lctx cfg f tySort with
        | .sort _ =>
          match cInferTypeV2 env lctx cfg nextFv f val with
          | none => none
          | some valTy =>
            if !cIsDefEqV2 env lctx cfg nextFv f valTy ty then none
            else
              let fv : CLocalDecl := { fvarId := nextFv, name := [], type := ty, val? := some val }
              let bodyInst := cInstantiate1 body (.fvar nextFv)
              match cInferTypeV2 env (fv :: lctx) cfg (nextFv + 1) f bodyInst with
              | some bodyTy => some (cInstantiate1 (cAbstractFVar nextFv bodyTy) val)
              | none => none
        | _ => none
    | .proj sNm idx s =>
      match cInferTypeV2 env lctx cfg nextFv f s with
      | none => none
      | some sTy => cProjFieldType env lctx cfg nextFv f sNm idx s sTy

/-- Strict `Prop` sort verification (`Γ ⊢ ty : Sort 0`), threading `nextFv` and fuel `f`. -/
def cIsPropTypeV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CExpr → Bool
  | 0, _ => false
  | f + 1, ty =>
    match cInferTypeV2 env lctx cfg nextFv f ty with
    | none => false
    | some s =>
      match cWhnfV2 env lctx cfg f s with
      | .sort u =>
        match cLevelNorm 16 u with
        | .zero => true
        | _ => false
      | _ => false

/-- `MetaCore` v2 definitional equality (`cIsDefEqV2`) with transparency-gated δ-unfolding,
    canonical-prelude-gated `Nat` literal equivalence, proof irrelevance (`Prop`), and α-equivalence. -/
def cIsDefEqV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CExpr → CExpr → Bool
  | 0, _, _ => false
  | f + 1, a0, b0 =>
    if cExprEq a0 b0 then true
    else
      let a := cWhnfV2 env lctx cfg f a0
      let b := cWhnfV2 env lctx cfg f b0
      if cExprEq a b then true
      else
        let natEq? : Option Bool :=
          if hasCanonicalNatCtors env then
            match evalNatExpr? a, evalNatExpr? b with
            | some na, some nb => some (Nat.beq na nb)
            | _, _ => none
          else none
        match natEq? with
        | some eqB => eqB
        | none =>
          match a, b with
          | .app f1 a1, .app f2 a2 =>
            cIsDefEqV2 env lctx cfg nextFv f f1 f2 &&
            cIsDefEqV2 env lctx cfg nextFv f a1 a2
          | .lam _ _ t1 b1, .lam _ _ t2 b2 =>
            cIsDefEqV2 env lctx cfg nextFv f t1 t2 &&
            let fv : CLocalDecl := { fvarId := nextFv, name := [], type := t1 }
            cIsDefEqV2 env (fv :: lctx) cfg (nextFv + 1) f
              (cInstantiate1 b1 (.fvar nextFv)) (cInstantiate1 b2 (.fvar nextFv))
          | .forallE _ _ t1 b1, .forallE _ _ t2 b2 =>
            cIsDefEqV2 env lctx cfg nextFv f t1 t2 &&
            let fv : CLocalDecl := { fvarId := nextFv, name := [], type := t1 }
            cIsDefEqV2 env (fv :: lctx) cfg (nextFv + 1) f
              (cInstantiate1 b1 (.fvar nextFv)) (cInstantiate1 b2 (.fvar nextFv))
          | .proj s1 i1 e1, .proj s2 i2 e2 =>
            cNameEq s1 s2 && Nat.beq i1 i2 && cIsDefEqV2 env lctx cfg nextFv f e1 e2
          | _, _ =>
            -- Proof irrelevance: two well-typed terms of the same `Prop` type are defeq!
            match cInferTypeV2 env lctx cfg nextFv f a, cInferTypeV2 env lctx cfg nextFv f b with
            | some ta, some tb =>
              cIsPropTypeV2 env lctx cfg nextFv f ta && cIsDefEqV2 env lctx cfg nextFv f ta tb
            | _, _ => false
end

/-! ### Cycle-Free Proof-Producing `SimpV2` (`cSimpV2`, Fail-Closed — ZERO `Nat` Fallback!) -/

structure CSimpRule where
  lhs   : CExpr
  rhs   : CExpr
  eqTy  : CExpr
  eqLvl : CLevel
  proof : CExpr
  perm  : Bool
  deriving Inhabited

structure CSimpRes where
  expr   : CExpr
  proof? : Option CExpr -- `some p` proves `orig = expr`; `none` means rfl (`orig = orig`)
  deriving Inhabited

def mkEqConst (lvl : CLevel) : CExpr := .const (mkCSimple bEq) [lvl]
def mkEqExpr (lvl : CLevel) (ty a b : CExpr) : CExpr := .app (.app (.app (mkEqConst lvl) ty) a) b
def mkEqReflExpr (lvl : CLevel) (ty a : CExpr) : CExpr :=
  .app (.app (.const (mkCStr2 bEq bRefl) [lvl]) ty) a
def mkEqTransExpr (lvl : CLevel) (ty a b c p1 p2 : CExpr) : CExpr :=
  cMkAppList (.const (mkCStr2 bEq bTrans) [lvl]) [ty, a, b, c, p1, p2]
def mkCongrArgExpr (u v : CLevel) (α β a1 a2 fn pf : CExpr) : CExpr :=
  cMkAppList (.const (mkCSimple bCongrArg) [u, v]) [α, β, a1, a2, fn, pf]
def mkCongrFunExpr (u v : CLevel) (α β f1 f2 pf a : CExpr) : CExpr :=
  cMkAppList (.const (mkCSimple bCongrFun) [u, v]) [α, β, f1, f2, pf, a]

def cExprInList (e : CExpr) : List CExpr → Bool
  | [] => false
  | x :: xs => cExprEq e x || cExprInList e xs

def trySimpRules (e : CExpr) (visited : List CExpr) : List CSimpRule → Option CSimpRes
  | [] => none
  | r :: rest =>
    if cExprEq e r.lhs then
      if cExprInList r.rhs visited then trySimpRules e visited rest
      else if r.perm && cExprCmp 32 r.rhs r.lhs != .lt then trySimpRules e visited rest
      else some { expr := r.rhs, proof? := some r.proof }
    else trySimpRules e visited rest

/-- Fail-closed sort-level inference (`Γ ⊢ ty : Sort u`, threading `nextFv`, ZERO fallback!). -/
def inferSortLvl? (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat)
    (ty : CExpr) : Option CLevel :=
  match cInferTypeV2 env lctx cfg nextFv 32 ty with
  | some s =>
    match cWhnfV2 env lctx cfg 24 s with
    | .sort u => some (cLevelNorm 16 u)
    | _ => none
  | none => none

/-- Fail-closed transitivity proof combinator for `SimpV2` (ZERO `.getD Nat` fallback!). -/
def combineSimpProof? (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat)
    (e0 : CExpr) (r1 r2 : CSimpRes) : Option CSimpRes :=
  match r1.proof?, r2.proof? with
  | none, none => some { expr := r2.expr, proof? := none }
  | some p1, none => some { expr := r2.expr, proof? := some p1 }
  | none, some p2 => some { expr := r2.expr, proof? := some p2 }
  | some p1, some p2 =>
    match cInferTypeV2 env lctx cfg nextFv 32 e0 with
    | none => none
    | some ty =>
      match inferSortLvl? env lctx cfg nextFv ty with
      | none => none
      | some u =>
        some { expr := r2.expr, proof? := some (mkEqTransExpr u ty e0 r1.expr r2.expr p1 p2) }

/-- Cycle-free fail-closed proof-producing `SimpV2` engine:
    1. β/ζ/proj/Nat reduction step (with cycle-guard visited list).
    2. Pre-order rewrite rules gated by `visited` + permutative `cExprCmp`.
    3. Fail-closed proof-producing congruence closure (`congrFun` / `congrArg`, ZERO `Nat` fallback).
    4. Post-order rewrite rules + fixpoint continuation. -/
def cSimpV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (rules : List CSimpRule)
    (nextFv : Nat) : Nat → List CExpr → CExpr → Option CSimpRes
  | 0, _, e => some { expr := e, proof? := none }
  | f + 1, visited, e =>
    let visited' := e :: visited
    -- Phase 1: Definitional reduction (β/ζ/proj/ground)
    let eW := cWhnfV2 env lctx cfg 16 e
    if !cExprEq eW e && !cExprInList eW visited' then
      cSimpV2 env lctx cfg rules nextFv f visited' eW
    else
      -- Phase 2: Pre-order rewrite
      match trySimpRules e visited' rules with
      | some r1 =>
        match cSimpV2 env lctx cfg rules nextFv f visited' r1.expr with
        | none => none
        | some r2 => combineSimpProof? env lctx cfg nextFv e r1 r2
      | none =>
        -- Phase 3: Fail-closed congruence closure on `.app fn arg`
        let rSub? : Option CSimpRes :=
          match e with
          | .app fn arg =>
            match cSimpV2 env lctx cfg rules nextFv f [] fn,
                  cSimpV2 env lctx cfg rules nextFv f [] arg with
            | some rF, some rA =>
              match rF.proof?, rA.proof? with
              | none, none => some { expr := e, proof? := none }
              | some pfF, none =>
                match cInferTypeV2 env lctx cfg nextFv 32 arg,
                      cInferTypeV2 env lctx cfg nextFv 32 e with
                | some α, some β =>
                  match inferSortLvl? env lctx cfg nextFv α,
                        inferSortLvl? env lctx cfg nextFv β with
                  | some u, some v =>
                    some { expr := .app rF.expr arg
                           proof? := some (mkCongrFunExpr u v α β fn rF.expr pfF arg) }
                  | _, _ => none
                | _, _ => none
              | none, some pfA =>
                match cInferTypeV2 env lctx cfg nextFv 32 arg,
                      cInferTypeV2 env lctx cfg nextFv 32 e with
                | some α, some β =>
                  match inferSortLvl? env lctx cfg nextFv α,
                        inferSortLvl? env lctx cfg nextFv β with
                  | some u, some v =>
                    some { expr := .app fn rA.expr
                           proof? := some (mkCongrArgExpr u v α β arg rA.expr fn pfA) }
                  | _, _ => none
                | _, _ => none
              | some pfF, some pfA =>
                match cInferTypeV2 env lctx cfg nextFv 32 arg,
                      cInferTypeV2 env lctx cfg nextFv 32 e with
                | some α, some β =>
                  match inferSortLvl? env lctx cfg nextFv α,
                        inferSortLvl? env lctx cfg nextFv β with
                  | some u, some v =>
                    let p1 := mkCongrFunExpr u v α β fn rF.expr pfF arg
                    let p2 := mkCongrArgExpr u v α β arg rA.expr rF.expr pfA
                    some { expr := .app rF.expr rA.expr
                           proof? := some (mkEqTransExpr v β e (.app rF.expr arg) (.app rF.expr rA.expr) p1 p2) }
                  | _, _ => none
                | _, _ => none
            | _, _ => none
          | _ => some { expr := e, proof? := none }
        match rSub? with
        | none => none
        | some rSub =>
          -- Phase 4: Post-order rewrite
          let visPost := if cExprEq rSub.expr e then visited' else rSub.expr :: visited'
          match trySimpRules rSub.expr visPost rules with
          | none => some rSub
          | some rPost =>
            match combineSimpProof? env lctx cfg nextFv e rSub rPost with
            | none => none
            | some r12 =>
              match cSimpV2 env lctx cfg rules nextFv f visPost r12.expr with
              | none => none
              | some rCont => combineSimpProof? env lctx cfg nextFv e r12 rCont

/-! ## Section 9: Core Prelude, Surface Elaborator (`Tier-1` + `MetaCore` v2 Tactics) & `MetaIr` -/

/-- Exact trusted prelude `.axio` entries shared between `seedCircuitPrelude` and `isPreludeAxiomEntry`. -/
def preludeEqEntry : CConstEntry :=
  let cProp := CExpr.sort .zero
  let uN := mkCSimple [117]
  let sU := CExpr.sort (CLevel.param uN)
  { name := mkCSimple bEq, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE (mkCSimple [97]) 1 sU
      (.forallE (mkCSimple [120]) 0 (.bvar 0) (.forallE (mkCSimple [121]) 0 (.bvar 1) cProp)),
    value? := none }

def preludeEqReflEntry : CConstEntry :=
  let uN := mkCSimple [117]
  let uP := CLevel.param uN
  let sU := CExpr.sort uP
  { name := mkCStr2 bEq bRefl, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE (mkCSimple [97]) 1 sU
      (.forallE (mkCSimple [120]) 0 (.bvar 0) (mkEqExpr uP (.bvar 1) (.bvar 0) (.bvar 0))),
    value? := none }

def preludeEqSymmEntry : CConstEntry :=
  let uN := mkCSimple [117]
  let uP := CLevel.param uN
  let sU := CExpr.sort uP
  { name := mkCStr2 bEq bSymm, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE (mkCSimple [97]) 1 sU (.forallE (mkCSimple [120]) 1 (.bvar 0)
      (.forallE (mkCSimple [121]) 1 (.bvar 1)
        (.forallE (mkCSimple [104]) 0 (mkEqExpr uP (.bvar 2) (.bvar 1) (.bvar 0))
          (mkEqExpr uP (.bvar 3) (.bvar 1) (.bvar 2))))),
    value? := none }

def preludeEqTransEntry : CConstEntry :=
  let uN := mkCSimple [117]
  let uP := CLevel.param uN
  let sU := CExpr.sort uP
  { name := mkCStr2 bEq bTrans, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE (mkCSimple [97]) 1 sU (.forallE (mkCSimple [120]) 1 (.bvar 0)
      (.forallE (mkCSimple [121]) 1 (.bvar 1) (.forallE (mkCSimple [122]) 1 (.bvar 2)
        (.forallE (mkCSimple [104]) 0 (mkEqExpr uP (.bvar 3) (.bvar 2) (.bvar 1))
          (.forallE (mkCSimple [104]) 0 (mkEqExpr uP (.bvar 4) (.bvar 2) (.bvar 1))
            (mkEqExpr uP (.bvar 5) (.bvar 4) (.bvar 2))))))),
    value? := none }

def preludeCongrArgEntry : CConstEntry :=
  let uN := mkCSimple [117]
  let vN := mkCSimple [118]
  let uP := CLevel.param uN
  let vP := CLevel.param vN
  let sU := CExpr.sort uP
  let sV := CExpr.sort vP
  let nUnder := mkCSimple [95]
  { name := mkCSimple bCongrArg, kind := .axio, isPrivate := false, levelParams := [uN, vN],
    type := .forallE (mkCSimple [97]) 1 sU (.forallE (mkCSimple [98]) 1 sV
      (.forallE (mkCSimple [120]) 1 (.bvar 1) (.forallE (mkCSimple [121]) 1 (.bvar 2)
        (.forallE (mkCSimple [102]) 0 (.forallE nUnder 0 (.bvar 3) (.bvar 3))
          (.forallE (mkCSimple [104]) 0 (mkEqExpr uP (.bvar 4) (.bvar 2) (.bvar 1))
            (mkEqExpr vP (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 2)))))))),
    value? := none }

def preludeCongrFunEntry : CConstEntry :=
  let uN := mkCSimple [117]
  let vN := mkCSimple [118]
  let uP := CLevel.param uN
  let vP := CLevel.param vN
  let sU := CExpr.sort uP
  let sV := CExpr.sort vP
  let nUnder := mkCSimple [95]
  { name := mkCSimple bCongrFun, kind := .axio, isPrivate := false, levelParams := [uN, vN],
    type := .forallE (mkCSimple [97]) 1 sU (.forallE (mkCSimple [98]) 1 sV
      (.forallE (mkCSimple [102]) 1 (.forallE nUnder 0 (.bvar 1) (.bvar 1))
        (.forallE (mkCSimple [103]) 1 (.forallE nUnder 0 (.bvar 2) (.bvar 2))
          (.forallE (mkCSimple [104]) 0
            (mkEqExpr (.imax uP vP) (.forallE nUnder 0 (.bvar 3) (.bvar 3)) (.bvar 1) (.bvar 0))
            (.forallE (mkCSimple [120]) 0 (.bvar 4)
              (mkEqExpr vP (.bvar 4) (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0)))))))),
    value? := none }

def isExactAxiomMatch (ce ref : CConstEntry) : Bool :=
  cNameEq ce.name ref.name &&
  !ce.isPrivate &&
  cNameListEq ce.levelParams ref.levelParams &&
  cExprEq ce.type ref.type &&
  ce.value?.isNone

/-- True iff `ce` is strictly one of the 7 exact trusted prelude axioms (with exact signature). -/
def isPreludeAxiomEntry (ce : CConstEntry) : Bool :=
  isExactAxiomMatch ce preludeNatAddEntry ||
  isExactAxiomMatch ce preludeEqEntry ||
  isExactAxiomMatch ce preludeEqReflEntry ||
  isExactAxiomMatch ce preludeEqSymmEntry ||
  isExactAxiomMatch ce preludeEqTransEntry ||
  isExactAxiomMatch ce preludeCongrArgEntry ||
  isExactAxiomMatch ce preludeCongrFunEntry

/-- Seed minimal core prelude (`Nat`, `Bool`, `True`, `False`, `Eq`, `congrArg`, `congrFun`). -/
def seedCircuitPrelude (env0 : CEnv) : CEnv :=
  let cProp := CExpr.sort .zero
  let cType := CExpr.sort (.succ .zero)
  let e1 := cEnvAdd env0 preludeNatEntry
  let e2 := cEnvAdd e1 preludeNatZeroEntry
  let e3 := cEnvAdd e2 preludeNatSuccEntry
  let e4 := cEnvAdd e3 preludeNatAddEntry
  let e5 := cEnvAdd e4 {
    name := mkCSimple bBool, kind := .induct 0 [mkCStr2 bBool bFalse, mkCStr2 bBool bTrue],
    isPrivate := false, levelParams := [], type := cType, value? := none }
  let cBool := CExpr.const (mkCSimple bBool) []
  let e6 := cEnvAdd e5 {
    name := mkCStr2 bBool bFalse, kind := .ctor (mkCSimple bBool) 0 0,
    isPrivate := false, levelParams := [], type := cBool, value? := none }
  let e7 := cEnvAdd e6 {
    name := mkCStr2 bBool bTrue, kind := .ctor (mkCSimple bBool) 0 0,
    isPrivate := false, levelParams := [], type := cBool, value? := none }
  let e8 := cEnvAdd e7 {
    name := mkCSimple bTrueCap, kind := .induct 0 [mkCStr2 bTrueCap bIntro],
    isPrivate := false, levelParams := [], type := cProp, value? := none }
  let e9 := cEnvAdd e8 {
    name := mkCStr2 bTrueCap bIntro, kind := .ctor (mkCSimple bTrueCap) 0 0,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bTrueCap) [], value? := none }
  let e10 := cEnvAdd e9 {
    name := mkCSimple bFalseCap, kind := .induct 0 [],
    isPrivate := false, levelParams := [], type := cProp, value? := none }
  let e11 := cEnvAdd e10 preludeEqEntry
  let e12 := cEnvAdd e11 preludeEqReflEntry
  let e13 := cEnvAdd e12 preludeEqSymmEntry
  let e14 := cEnvAdd e13 preludeEqTransEntry
  let e15 := cEnvAdd e14 preludeCongrArgEntry
  cEnvAdd e15 preludeCongrFunEntry

/-- Resolve a dotted identifier against `lctx` (including `s.field` structure projections!) or `env`.
    **Pollack Defense 1:** returns `none` on any unbound identifier (ZERO auto-implicit insertion!). -/
def resolveSTermIdent (env : CEnv) (lctx : List CLocalDecl) (bs : List Nat) : Option CExpr :=
  match lctxFindByName? bs lctx with
  | some d => some (.fvar d.fvarId)
  | none =>
    let nm := cNameOfDottedBytes bs
    match cEnvFind? env nm with
    | some ce =>
      let lvls := ce.levelParams.map (fun _ => CLevel.succ .zero)
      some (.const ce.name lvls)
    | none =>
      -- Try `x.field` structure projection on a local variable!
      match splitDotBytesAux bs [] [] with
      | [varSeg, fieldSeg] =>
        match lctxFindByName? varSeg lctx with
        | some d =>
          match cAppSpine d.type with
          | (.const sNm _, _) =>
            match cEnvFindStruct? env sNm with
            | some sm =>
              let rec findFieldIdx (idx : Nat) : List (List Nat × CExpr) → Option Nat
                | [] => none
                | (fn, _) :: rest => if bytesEq fn fieldSeg then some idx else findFieldIdx (idx + 1) rest
              match findFieldIdx 0 sm.fields with
              | some fIdx => some (.proj sNm fIdx (.fvar d.fvarId))
              | none => none
            | none => none
          | _ => none
        | none => none
      | _ => none

/-- Extract a `CSimpRule` from a local hypothesis `(fvarId, hypType)` if `hypType = Eq α lhs rhs`. -/
def mkSimpRuleFromHyp? (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig)
    (d : CLocalDecl) : Option CSimpRule :=
  let tyW := cWhnfV2 env lctx cfg 24 d.type
  match cAppSpine tyW with
  | (.const nm us, [eqTy, lhs, rhs]) =>
    if cNameEq nm (mkCSimple bEq) then
      let lvl := match us with | u :: _ => u | [] => .succ .zero
      some { lhs, rhs, eqTy, eqLvl := lvl, proof := .fvar d.fvarId, perm := false }
    else none
  | _ => none

/-- Fail-closed collection of `CSimpRule`s from named local/env equality lemmas
    (instantiates universe parameters on env constants and rejects unknown/non-equality rules!). -/
def collectSimpRules? (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) :
    List (List Nat) → Option (List CSimpRule)
  | [] => some []
  | rNm :: rest =>
    match collectSimpRules? env lctx cfg rest with
    | none => none
    | some tail =>
      match lctxFindByName? rNm lctx with
      | some d =>
        match mkSimpRuleFromHyp? env lctx cfg d with
        | some r => some (r :: tail)
        | none => none
      | none =>
        match cEnvFind? env (cNameOfDottedBytes rNm) with
        | some ce =>
          let lvls := ce.levelParams.map (fun _ => CLevel.succ .zero)
          let tyInst := cSubstLevelExpr ce.levelParams lvls ce.type
          let tyW := cWhnfV2 env lctx cfg 24 tyInst
          match cAppSpine tyW with
          | (.const nm us, [eqTy, lhs, rhs]) =>
            if cNameEq nm (mkCSimple bEq) then
              let lvl := match us with | u :: _ => u | [] => .succ .zero
              some ({ lhs, rhs, eqTy, eqLvl := lvl, proof := .const ce.name lvls, perm := false } :: tail)
            else none
          | _ => none
        | none => none

def findAssumptionLoop (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig)
    (nextFv : Nat) (goalTy : CExpr) : List CLocalDecl → Option CExpr
  | [] => none
  | d :: rest =>
    if cIsDefEqV2 env lctx cfg nextFv 32 d.type goalTy then some (.fvar d.fvarId)
    else findAssumptionLoop env lctx cfg nextFv goalTy rest

/-- Convert a concrete surface universe level `Nat` into `CLevel` (`Sort 0 = Prop`, `Sort 1 = Type 0`, ...). -/
def natToCLevel : Nat → CLevel
  | 0 => .zero
  | n + 1 => .succ (natToCLevel n)

-- Elaborate a surface `STerm` + `MetaCore` v2 / `SimpV2` tactic scripts into a kernel `CExpr`
-- (zero auto-implicits, zero `sorry`/`admit`/`native_decide`!).
mutual
def elabSTerm (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → STerm → Option CExpr → Option CExpr
  | 0, _, _ => none
  | f + 1, st, expTy? =>
    match st with
    | .ident bs => resolveSTermIdent env lctx bs
    | .natLit n => some (.natLit n)
    | .sort u => if Nat.blt 32 u then none else some (.sort (natToCLevel u))
    | .app fnS argS =>
      match elabSTerm env lctx cfg nextFv f fnS none, elabSTerm env lctx cfg nextFv f argS none with
      | some fnE, some argE => some (.app fnE argE)
      | _, _ => none
    | .add aS bS =>
      match elabSTerm env lctx cfg nextFv f aS none, elabSTerm env lctx cfg nextFv f bS none with
      | some aE, some bE => some (.app (.app (.const (mkCStr2 bNat bAdd) []) aE) bE)
      | _, _ => none
    | .eq aS bS =>
      match elabSTerm env lctx cfg nextFv f aS none, elabSTerm env lctx cfg nextFv f bS none with
      | some aE, some bE =>
        match cInferTypeV2 env lctx cfg nextFv 48 aE with
        | some tyA =>
          match inferSortLvl? env lctx cfg nextFv tyA with
          | some u => some (mkEqExpr u tyA aE bE)
          | none => none
        | none => none
      | _, _ => none
    | .lam nm ty? bodyS =>
      let domTy? : Option CExpr :=
        match ty? with
        | some tS => elabSTerm env lctx cfg nextFv f tS none
        | none =>
          match expTy? with
          | some et =>
            match cWhnfV2 env lctx cfg 24 et with
            | .forallE _ _ dom _ => some dom
            | _ => none
          | none => none
      match domTy? with
      | none => none
      | some domTy =>
        let fv : CLocalDecl := { fvarId := nextFv, name := nm, type := domTy }
        let expBody? := match expTy? with
          | some et =>
            match cWhnfV2 env lctx cfg 24 et with
            | .forallE _ _ _ cod => some (cInstantiate1 cod (.fvar nextFv))
            | _ => none
          | none => none
        match elabSTerm env (fv :: lctx) cfg (nextFv + 1) f bodyS expBody? with
        | some bE => some (.lam (mkCSimple nm) 0 domTy (cAbstractFVar nextFv bE))
        | none => none
    | .forallE nm bi tyS bodyS =>
      match elabSTerm env lctx cfg nextFv f tyS none with
      | none => none
      | some tyE =>
        let fv : CLocalDecl := { fvarId := nextFv, name := nm, type := tyE }
        match elabSTerm env (fv :: lctx) cfg (nextFv + 1) f bodyS none with
        | some bE => some (.forallE (mkCSimple nm) bi tyE (cAbstractFVar nextFv bE))
        | none => none
    | .letE nm ty? valS bodyS =>
      match elabSTerm env lctx cfg nextFv f valS none with
      | none => none
      | some valE =>
        let vTy? := match ty? with
          | some tS => elabSTerm env lctx cfg nextFv f tS none
          | none => cInferTypeV2 env lctx cfg nextFv 32 valE
        match vTy? with
        | none => none
        | some vTy =>
          let fv : CLocalDecl := { fvarId := nextFv, name := nm, type := vTy, val? := some valE }
          match elabSTerm env (fv :: lctx) cfg (nextFv + 1) f bodyS expTy? with
          | some bE => some (.letE (mkCSimple nm) false vTy valE (cAbstractFVar nextFv bE))
          | none => none
    | .proj baseS fieldSeg =>
      match elabSTerm env lctx cfg nextFv f baseS none with
      | none => none
      | some baseE =>
        match cInferTypeV2 env lctx cfg nextFv 32 baseE with
        | none => none
        | some baseTy =>
          match cAppSpine (cWhnfV2 env lctx cfg 24 baseTy) with
          | (.const sNm _, _) =>
            match cEnvFindStruct? env sNm with
            | some sm =>
              let rec findIdx (i : Nat) : List (List Nat × CExpr) → Option Nat
                | [] => none
                | (fn, _) :: rest => if bytesEq fn fieldSeg then some i else findIdx (i + 1) rest
              match findIdx 0 sm.fields with
              | some fIdx => some (.proj sNm fIdx baseE)
              | none => none
            | none => none
          | _ => none
    | .byTacs tacs =>
      match expTy? with
      | none => none
      | some goalTy => elabTacticList env lctx cfg nextFv f goalTy tacs

/-- Goal-directed `MetaCore` v2 + `SimpV2` tactic prover (`intro`, `rfl`, `trivial`, `exact`,
    `assumption`, `simp`, `done`; fails closed on `sorry`/`admit`/`native_decide`/opaque tactics!). -/
def elabTacticList (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CExpr → List CTac → Option CExpr
  | 0, _, _ => none
  | _, _, [] => none
  | f + 1, goalTy, tac :: rest =>
    match tac with
    | .intro [] =>
      -- `intros` (introduce one binder if goal is a forall, or pass through if rest solves it)
      match cWhnfV2 env lctx cfg 24 goalTy with
      | .forallE nm _ dom cod =>
        let nmBs := match nm with | .str _ s => s | _ => [120]
        let fv : CLocalDecl := { fvarId := nextFv, name := nmBs, type := dom }
        let subGoal := cInstantiate1 cod (.fvar nextFv)
        match elabTacticList env (fv :: lctx) cfg (nextFv + 1) f subGoal rest with
        | some pf => some (.lam nm 0 dom (cAbstractFVar nextFv pf))
        | none => none
      | _ => elabTacticList env lctx cfg nextFv f goalTy rest
    | .intro (n :: ns) =>
      match cWhnfV2 env lctx cfg 24 goalTy with
      | .forallE _ _ dom cod =>
        let fv : CLocalDecl := { fvarId := nextFv, name := n, type := dom }
        let subGoal := cInstantiate1 cod (.fvar nextFv)
        let nextTacs := match ns with | [] => rest | _ => .intro ns :: rest
        match elabTacticList env (fv :: lctx) cfg (nextFv + 1) f subGoal nextTacs with
        | some pf => some (.lam (mkCSimple n) 0 dom (cAbstractFVar nextFv pf))
        | none => none
      | _ => none
    | .rfl | .trivial =>
      let gW := cWhnfV2 env lctx cfg 24 goalTy
      match cAppSpine gW with
      | (.const nm us, [eqTy, lhs, rhs]) =>
        if cNameEq nm (mkCSimple bEq) && cIsDefEqV2 env lctx cfg nextFv 32 lhs rhs then
          let lvl := match us with | u :: _ => u | [] => .succ .zero
          match rest with
          | [] | [.done] => some (mkEqReflExpr lvl eqTy lhs)
          | _ => none
        else none
      | (.const nm _, []) =>
        if cNameEq nm (mkCSimple bTrueCap) then
          match rest with
          | [] | [.done] => some (.const (mkCStr2 bTrueCap bIntro) [])
          | _ => none
        else none
      | _ => none
    | .exact toks =>
      match parseTermFuel 64 toks with
      | some (tmS, []) =>
        match elabSTerm env lctx cfg nextFv f tmS (some goalTy) with
        | some e =>
          match cInferTypeV2 env lctx cfg nextFv 32 e with
          | some eTy =>
            if cIsDefEqV2 env lctx cfg nextFv 32 eTy goalTy then
              match rest with
              | [] | [.done] => some e
              | _ => none
            else none
          | none => none
        | none => none
      | _ => none
    | .assumption =>
      match findAssumptionLoop env lctx cfg nextFv goalTy lctx with
      | some pf =>
        match rest with
        | [] | [.done] => some pf
        | _ => none
      | none => none
    | .simp onlyMode ruleNames =>
      match collectSimpRules? env lctx cfg ruleNames with
      | none => none
      | some rules =>
        -- P2-2: `simp only` runs at reducible transparency (`1`), honoring `respectTransparency`!
        let simpCfg : CMetaConfig :=
          if onlyMode then { cfg with transparency := 1 } else cfg
        let gW := cWhnfV2 env lctx cfg 24 goalTy
        match cAppSpine gW with
        | (.const nm us, [eqTy, lhs, rhs]) =>
          if cNameEq nm (mkCSimple bEq) then
            let lvl := match us with | u :: _ => u | [] => .succ .zero
            match cSimpV2 env lctx simpCfg rules nextFv 24 [] lhs,
                  cSimpV2 env lctx simpCfg rules nextFv 24 [] rhs with
            | some rL, some rR =>
              if cIsDefEqV2 env lctx cfg nextFv 32 rL.expr rR.expr then
                let pf := match rL.proof?, rR.proof? with
                  | none, none => mkEqReflExpr lvl eqTy lhs
                  | some pL, none => pL
                  | none, some pR =>
                    cMkAppList (.const (mkCStr2 bEq bSymm) [lvl]) [eqTy, rhs, rR.expr, pR]
                  | some pL, some pR =>
                    let pRSymm := cMkAppList (.const (mkCStr2 bEq bSymm) [lvl]) [eqTy, rhs, rR.expr, pR]
                    mkEqTransExpr lvl eqTy lhs rR.expr rhs pL pRSymm
                -- Kernel-verify the produced `simp` proof term against `goalTy`!
                match cInferTypeV2 env lctx cfg nextFv 48 pf with
                | some pfTy =>
                  if cIsDefEqV2 env lctx cfg nextFv 32 pfTy goalTy then
                    match rest with
                    | [] | [.done] => some pf
                    | _ => none
                  else none
                | none => none
              else none
            | _, _ => none
          else none
        | _ => none
    | .done | .opaqueTactic .. => none
end

/-- Elaborate binder telescope `(x₁ : T₁) ... (xₖ : Tₖ)` into local context + FVar list,
    enforcing `Tᵢ : Sort u` for every binder! -/
def elabBindersAux (env : CEnv) (cfg : CMetaConfig) :
    List SBinder → List CLocalDecl → Nat → List (CName × Nat × Nat × CExpr) →
    Option (List CLocalDecl × Nat × List (CName × Nat × Nat × CExpr))
  | [], lctx, nextFv, rev => some (lctx, nextFv, rev.reverse)
  | b :: rest, lctx, nextFv, rev =>
    match elabSTerm env lctx cfg nextFv 64 b.ty none with
    | none => none
    | some tyE =>
      match inferSortLvl? env lctx cfg nextFv tyE with
      | none => none
      | some _ =>
        let fv : CLocalDecl := { fvarId := nextFv, name := b.name, type := tyE }
        elabBindersAux env cfg rest (fv :: lctx) (nextFv + 1)
          ((mkCSimple b.name, b.bi, nextFv, tyE) :: rev)

def wrapForalls : List (CName × Nat × Nat × CExpr) → CExpr → CExpr
  | [], body => body
  | (nm, bi, fvId, ty) :: rest, body =>
    .forallE nm bi ty (cAbstractFVar fvId (wrapForalls rest body))

def wrapLambdas : List (CName × Nat × Nat × CExpr) → CExpr → CExpr
  | [], body => body
  | (nm, bi, fvId, ty) :: rest, body =>
    .lam nm bi ty (cAbstractFVar fvId (wrapLambdas rest body))

/-- Check whether `declKind` forbids Tier-1 `proofWitness?`
    (EXACT match to `VerifyElabV2.declKindForbidsProofWitness`!). -/
def sDeclKindForbidsWitness : SDeclKind → Bool
  | .thm | .inst => false
  | _ => true

/-- True iff constant `nm` occurs syntactically anywhere inside `e`. -/
def cExprMentionsConst (nm : CName) : CExpr → Bool
  | .const h _ => cNameEq h nm
  | .app f a => cExprMentionsConst nm f || cExprMentionsConst nm a
  | .lam _ _ t b => cExprMentionsConst nm t || cExprMentionsConst nm b
  | .forallE _ _ t b => cExprMentionsConst nm t || cExprMentionsConst nm b
  | .letE _ _ t v b =>
    cExprMentionsConst nm t || cExprMentionsConst nm v || cExprMentionsConst nm b
  | .proj s _ e => cNameEq s nm || cExprMentionsConst nm e
  | _ => false

/-- Strict positivity check for inductive argument binder types: `indNm` MUST NOT occur
    to the left of an arrow or inside index/parameter arguments of another type constructor. -/
def cExprStrictlyPositiveArg (indNm : CName) : CExpr → Bool
  | .forallE _ _ dom body =>
    !cExprMentionsConst indNm dom && cExprStrictlyPositiveArg indNm body
  | e =>
    if !cExprMentionsConst indNm e then true
    else
      let (hd, args) := cAppSpine e
      match hd with
      | .const h _ => cNameEq h indNm && args.all (fun a => !cExprMentionsConst indNm a)
      | _ => false

/-- Check parameter prefix of an inductive constructor type against `pInfo` (uniformity!). -/
def checkCtorParamsAux (env : CEnv) (cfg : CMetaConfig) (lctx : List CLocalDecl) (nextFv : Nat) :
    List (CName × Nat × Nat × CExpr) → CExpr → Option (List CLocalDecl × CExpr)
  | [], body => some (lctx, body)
  | (_, _, pFv, pTy) :: rest, .forallE _ _ dom body =>
    if !cIsDefEqV2 env lctx cfg nextFv 32 dom pTy then none
    else
      let fv : CLocalDecl := { fvarId := pFv, name := [], type := pTy }
      checkCtorParamsAux env cfg (fv :: lctx) nextFv rest (cInstantiate1 body (.fvar pFv))
  | _ :: _, _ => none

/-- Verify constructor return arguments match exact uniform parameter fvars `pFvs` (exact arity!). -/
def checkCtorRetArgsAux (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    List CExpr → List Nat → Bool
  | [], [] => true
  | a :: as, fv :: fvs =>
    cIsDefEqV2 env lctx cfg nextFv 32 a (.fvar fv) &&
    checkCtorRetArgsAux env lctx cfg nextFv as fvs
  | _, _ => false

/-- Validate inductive constructor field binders and return type:
    1. Strict positivity of every field binder (`cExprStrictlyPositiveArg`),
    2. Predicativity (`domLvl ≤ indSort`) for every non-`Prop` inductive (`P1-4`!),
    3. Exact return head `indNm` with exact parameter uniformity & arity (`checkCtorRetArgsAux`),
    returning `some numFields` on success! -/
def checkCtorFieldsAndRetAux (env : CEnv) (cfg : CMetaConfig) (indNm : CName)
    (indSort : CLevel) (pFvs : List Nat) :
    Nat → List CLocalDecl → Nat → CExpr → Nat → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, lctx, nextFv, .forallE _ _ dom body, nFields =>
    if !cExprStrictlyPositiveArg indNm dom then none
    else match inferSortLvl? env lctx cfg nextFv dom with
    | none => none
    | some domLvl =>
      if !isPropSort indSort && !cLevelLe domLvl indSort then none
      else
        let fv : CLocalDecl := { fvarId := nextFv, name := [], type := dom }
        checkCtorFieldsAndRetAux env cfg indNm indSort pFvs fuel (fv :: lctx) (nextFv + 1)
          (cInstantiate1 body (.fvar nextFv)) (nFields + 1)
  | _ + 1, lctx, nextFv, ret, nFields =>
    let (hd, args) := cAppSpine (cWhnfV2 env lctx cfg 24 ret)
    match hd with
    | .const h us =>
      if cNameEq h indNm && us.isEmpty &&
         args.all (fun a => !cExprMentionsConst indNm a) &&
         checkCtorRetArgsAux env lctx cfg nextFv args pFvs then
        some nFields
      else none
    | _ => none

def addIndCtorsAux (cfg : CMetaConfig) (d : SDecl) (fullNm : CName) (indSort : CLevel)
    (pInfo : List (CName × Nat × Nat × CExpr)) (nextFv0 : Nat) (curEnv : CEnv) :
    List SCtorDecl → Option CEnv
  | [] => some curEnv
  | c :: cs =>
    match elabSTerm curEnv [] cfg 1 64 c.ty none with
    | none => none
    | some cTy =>
      if cHasLooseBVars cTy || cHasFVar cTy || cExprMentionsBannedAxiom cTy then none
      else match inferSortLvl? curEnv [] cfg 1 cTy with
      | none => none
      | some _ =>
        match checkCtorParamsAux curEnv cfg [] nextFv0 pInfo cTy with
        | none => none
        | some (pLctx, afterParams) =>
          let pFvs := pInfo.map (fun x => x.2.2.1)
          match checkCtorFieldsAndRetAux curEnv cfg fullNm indSort pFvs 128 pLctx nextFv0 afterParams 0 with
          | none => none
          | some numFields =>
            match cEnvAdd? curEnv {
              name := mkCStr2 d.name c.name, kind := .ctor fullNm d.binders.length numFields,
              isPrivate := d.isPrivate, levelParams := [], type := cTy, value? := none } with
            | none => none
            | some eNext => addIndCtorsAux cfg d fullNm indSort pInfo nextFv0 eNext cs

/-- Elaborate structure fields sequentially under `(params ++ priorFields)`, verifying
    `fTy : Sort fLvl` for every field, enforcing:
    - **FINAL P0-1:** structures CANNOT be recursive (`cExprMentionsConst fullNm fTy = false`),
      blocking negative-recursive `structure Bad : Prop/Type where h : Bad -> 0 = 1`!
    - **P0-1:** `Prop`-sorted structures (`isPropSort indSort`) MUST contain ONLY `Prop` fields!
    - **P1-4:** non-`Prop` structures MUST satisfy predicativity (`cLevelLe fLvl indSort`)! -/
def elabStructFieldsAux (cfg : CMetaConfig) (fullNm : CName) (indSort : CLevel) (curEnv : CEnv) :
    List SFieldDecl → List CLocalDecl → Nat → List Nat →
    List (List Nat × CExpr) → List (CName × Nat × Nat × CExpr) →
    Option (List (List Nat × CExpr) × List (CName × Nat × Nat × CExpr))
  | [], _, _, _, revSm, revB => some (revSm.reverse, revB.reverse)
  | fd :: rest, lctx, nextFv, revFvs, revSm, revB =>
    match elabSTerm curEnv lctx cfg nextFv 64 fd.ty none with
    | none => none
    | some fTy =>
      if cExprMentionsBannedAxiom fTy || cExprMentionsConst fullNm fTy then none
      else match inferSortLvl? curEnv lctx cfg nextFv fTy with
      | none => none
      | some fLvl =>
        if isPropSort indSort && !isPropSort fLvl then none
        else if !isPropSort indSort && !cLevelLe fLvl indSort then none
        else
          let absTy := cAbstractFVarStack 0 revFvs fTy
          let fv : CLocalDecl := { fvarId := nextFv, name := fd.name, type := fTy }
          elabStructFieldsAux cfg fullNm indSort curEnv rest (fv :: lctx) (nextFv + 1) (nextFv :: revFvs)
            ((fd.name, absTy) :: revSm) ((mkCSimple fd.name, 0, nextFv, fTy) :: revB)

def addStructProjsAux (d : SDecl) (fullNm : CName)
    (pInfo : List (CName × Nat × Nat × CExpr)) (sApp : CExpr)
    (curEnv : CEnv) (idx : Nat) :
    List (List Nat × CExpr) → Option CEnv
  | [] => some curEnv
  | (fn, absFTy) :: rest =>
    -- Project field `idx` on `(s : Struct params...)`, substituting prior fields `(proj 0 s ...)`
    -- into `absFTy` while leaving param bvars bound by `pInfo`!
    let nS := mkCSimple [115]
    let priorRev := mkPriorProjsRevAux fullNm (.bvar 0) idx 0 []
    let bodyFTy := cInstantiateRevList priorRev (cLiftBVars 1 idx absFTy)
    let pTy := wrapForalls pInfo (.forallE nS 0 sApp bodyFTy)
    let pVal := wrapLambdas pInfo (.lam nS 0 sApp (.proj fullNm idx (.bvar 0)))
    if cHasLooseBVars pTy || cHasFVar pTy || cHasLooseBVars pVal || cHasFVar pVal then none
    else match cEnvAdd? curEnv {
      name := mkCStr2 d.name fn, kind := .defn true 1,
      isPrivate := d.isPrivate, levelParams := [], type := pTy, value? := some pVal } with
    | none => none
    | some eNext => addStructProjsAux d fullNm pInfo sApp eNext (idx + 1) rest

/-- Factored Tier-1 witnessed theorem elaborator:
    checks `Prop` sort, anti-smuggling, non-shadowing, AND kernel-typechecks `w.proofTerm : finalType`! -/
def elabWitnessedDecl (declCfg : CMetaConfig) (env : CEnv) (d : SDecl)
    (w : TheoremProofWitnessCore) (consumed : List CName) : Option (CEnv × List CName) :=
  let fullNm := mkCSimple d.name
  if sDeclKindForbidsWitness d.kind then none
  else match d.retType?, d.body? with
  | some retTyS, some bodyS =>
    if !checkSTermNoSmuggling bodyS || !checkToksNoSmuggling d.whereToks then none
    else match elabBindersAux env declCfg d.binders [] 1 [] with
    | none => none
    | some (lctx, nextFv, bInfo) =>
      match elabSTerm env lctx declCfg nextFv 64 retTyS none with
      | none => none
      | some retTyE =>
        let finalType := wrapForalls bInfo retTyE
        if cHasLooseBVars finalType || cHasFVar finalType then none
        else if !cIsPropTypeV2 env [] declCfg 1 48 finalType then none
        else if !w.levelParams.isEmpty then none
        else if cExprMentionsBannedAxiom finalType || cExprMentionsBannedAxiom w.proofTerm then none
        else
          -- P0-2 CRITICAL FAIL-CLOSED CHECK: kernel-typecheck `w.proofTerm : finalType`!
          match cInferTypeV2 env [] declCfg 1 64 w.proofTerm with
          | none => none
          | some witTy =>
            if !cIsDefEqV2 env [] declCfg 1 48 witTy finalType then none
            else match cEnvAdd? env {
              name := fullNm, kind := .thm, isPrivate := d.isPrivate,
              levelParams := [], type := finalType, value? := some w.proofTerm
            } with
            | none => none
            | some env1 => some (env1, fullNm :: consumed)
  | _, _ => none

/-- Factored `inductive` elaborator:
    - Typechecks `d.retType?` with `cInferTypeV2` BEFORE `cWhnfV2` (`P1-4`),
    - Enforces strict positivity, predicativity (`domLvl ≤ indSort`), and parameter uniformity,
    - Does NOT install a dummy `.rec : Type 0` constant (`P1-4`)! -/
def elabInductDecl (declCfg : CMetaConfig) (env : CEnv) (d : SDecl) (consumed : List CName) :
    Option (CEnv × List CName) :=
  let fullNm := mkCSimple d.name
  match elabBindersAux env declCfg d.binders [] 1 [] with
  | none => none
  | some (lctx, nextFv, bInfo) =>
    let retLvl? : Option CLevel := match d.retType? with
      | none => some (.succ .zero)
      | some tS =>
        match elabSTerm env lctx declCfg nextFv 64 tS none with
        | none => none
        | some tE =>
          match cInferTypeV2 env lctx declCfg nextFv 48 tE with
          | none => none
          | some _ =>
            match cWhnfV2 env lctx declCfg 24 tE with
            | .sort u => some (cLevelNorm 16 u)
            | _ => none
    match retLvl? with
    | none => none
    | some indSort =>
      let indTy := wrapForalls bInfo (.sort indSort)
      if cHasLooseBVars indTy || cHasFVar indTy || cExprMentionsBannedAxiom indTy then none
      else
        let ctorNames := d.ctors.map (fun c => mkCStr2 d.name c.name)
        match cEnvAdd? env {
          name := fullNm, kind := .induct d.binders.length ctorNames,
          isPrivate := d.isPrivate, levelParams := [], type := indTy, value? := none } with
        | none => none
        | some env1 =>
          match addIndCtorsAux declCfg d fullNm indSort bInfo nextFv env1 d.ctors with
          | none => none
          | some env2 => some (env2, consumed)

/-- Factored `structure`/`class` elaborator:
    - Typechecks `d.retType?` with `cInferTypeV2` BEFORE `cWhnfV2` (`P1-4`),
    - Rejects non-`Prop` fields on `Prop`-sorted structures (`P0-1`),
    - Enforces predicativity (`fLvl ≤ indSort`) on non-`Prop` structures (`P1-4`)! -/
def elabStructDecl (declCfg : CMetaConfig) (env : CEnv) (d : SDecl) (consumed : List CName) :
    Option (CEnv × List CName) :=
  let fullNm := mkCSimple d.name
  let ctorNm := mkCStr2 d.name bMk
  match elabBindersAux env declCfg d.binders [] 1 [] with
  | none => none
  | some (pLctx, nextFv, pInfo) =>
    let retLvl? : Option CLevel := match d.retType? with
      | none => some (.succ .zero)
      | some tS =>
        match elabSTerm env pLctx declCfg nextFv 64 tS none with
        | none => none
        | some tE =>
          match cInferTypeV2 env pLctx declCfg nextFv 48 tE with
          | none => none
          | some _ =>
            match cWhnfV2 env pLctx declCfg 24 tE with
            | .sort u => some (cLevelNorm 16 u)
            | _ => none
    match retLvl? with
    | none => none
    | some indSort =>
      let structTy := wrapForalls pInfo (.sort indSort)
      if cHasLooseBVars structTy || cHasFVar structTy || cExprMentionsBannedAxiom structTy then none
      else match cEnvAdd? env {
        name := fullNm, kind := .induct d.binders.length [ctorNm],
        isPrivate := d.isPrivate, levelParams := [], type := structTy, value? := none } with
      | none => none
      | some env1 =>
        let pRevFvs := (pInfo.map (fun x => x.2.2.1)).reverse
        match elabStructFieldsAux declCfg fullNm indSort env1 d.fields pLctx nextFv pRevFvs [] [] with
        | none => none
        | some (smFields, fBInfo) =>
          let pFVarArgs := pInfo.map (fun x => CExpr.fvar x.2.2.1)
          let sApp := cMkAppList (.const fullNm []) pFVarArgs
          let ctorTy := wrapForalls (pInfo ++ fBInfo) sApp
          if cHasLooseBVars ctorTy || cHasFVar ctorTy then none
          else match cEnvAdd? env1 {
            name := ctorNm, kind := .ctor fullNm d.binders.length smFields.length,
            isPrivate := d.isPrivate, levelParams := [], type := ctorTy, value? := none } with
          | none => none
          | some env2 =>
            let sm : CStructMeta := {
              structNm := fullNm, ctorNm, numParams := d.binders.length, fields := smFields
            }
            match cEnvAddStruct? env2 sm with
            | none => none
            | some env3 =>
              match addStructProjsAux d fullNm pInfo sApp env3 0 smFields with
              | none => none
              | some env4 => some (env4, consumed)

/-- Factored `def`/`abbrev`/`theorem`/`opaque`/`instance` elaborator (fail-closed typecheck!). -/
def elabValueDecl (declCfg : CMetaConfig) (env : CEnv) (d : SDecl) (consumed : List CName) :
    Option (CEnv × List CName) :=
  let fullNm := mkCSimple d.name
  match d.body? with
  | none => none
  | some bodyS =>
    if !checkSTermNoSmuggling bodyS || !checkToksNoSmuggling d.whereToks then none
    else match elabBindersAux env declCfg d.binders [] 1 [] with
    | none => none
    | some (lctx, nextFv, bInfo) =>
      let retCheck? : Option (Option CExpr) := match d.retType? with
        | none => some none
        | some tS =>
          match elabSTerm env lctx declCfg nextFv 64 tS none with
          | none => none
          | some tE =>
            match inferSortLvl? env lctx declCfg nextFv tE with
            | none => none
            | some _ => some (some tE)
      match retCheck? with
      | none => none
      | some retTy? =>
        match elabSTerm env lctx declCfg nextFv 64 bodyS retTy? with
        | none => none
        | some bodyE =>
          match cInferTypeV2 env lctx declCfg nextFv 64 bodyE with
          | none => none
          | some inferredRet =>
            let okTy := match retTy? with
              | some expT => cIsDefEqV2 env lctx declCfg nextFv 48 inferredRet expT
              | none => true
            if !okTy then none
            else
              let finalRet := retTy?.getD inferredRet
              let finalType := wrapForalls bInfo finalRet
              let finalVal := wrapLambdas bInfo bodyE
              if cHasLooseBVars finalType || cHasFVar finalType ||
                 cHasLooseBVars finalVal || cHasFVar finalVal ||
                 cExprMentionsBannedAxiom finalType || cExprMentionsBannedAxiom finalVal then none
              else if d.kind == .thm && !cIsPropTypeV2 env [] declCfg 1 48 finalType then none
              else
                let ck : CConstKind := match d.kind with
                  | .thm => .thm
                  | .abbrev => .defn true 1
                  | .opaq => .opaq
                  | _ => .defn false 1
                match cEnvAdd? env {
                  name := fullNm, kind := ck, isPrivate := d.isPrivate,
                  levelParams := [], type := finalType, value? := some finalVal } with
                | none => none
                | some env1 => some (env1, consumed)

/-- Elaborate one module declaration (rejecting `unsafe`/`partial`, shadowing, unchecked user
    `axiom`s, and unverified Tier-1 proof witnesses!). -/
def elabOneDecl (cfg : CMetaConfig) (wb? : Option (List TheoremProofWitnessCore))
    (env : CEnv) (d : SDecl) (consumed : List CName) : Option (CEnv × List CName) :=
  -- Pollack Defense 5: forbid unsafe / partial declarations!
  if d.isUnsafe || d.isPartial then none
  else
    let fullNm := mkCSimple d.name
    -- P0-3: reject duplicate / shadowing constant names!
    match cEnvFind? env fullNm with
    | some _ => none
    | none =>
      let declCfg : CMetaConfig := { cfg with respectTransparency := d.respectTrans }
      let wit? := match wb? with
        | some ws => findWitnessByName? fullNm ws
        | none => none
      match wit? with
      | some w => elabWitnessedDecl declCfg env d w consumed
      | none =>
        match d.kind with
        | .induct => elabInductDecl declCfg env d consumed
        | .struct | .cls => elabStructDecl declCfg env d consumed
        -- P0-3: reject all unchecked user `axiom` declarations fail-closed!
        | .axio => none
        | .defn | .abbrev | .thm | .opaq | .inst => elabValueDecl declCfg env d consumed

def elabDeclList (cfg : CMetaConfig) (wb? : Option (List TheoremProofWitnessCore)) :
    List SDecl → CEnv → List CName → Option (CEnv × List CName)
  | [], env, consumed => some (env, consumed)
  | d :: rest, env, consumed =>
    match elabOneDecl cfg wb? env d consumed with
    | none => none
    | some (env1, cons1) => elabDeclList cfg wb? rest env1 cons1

/-- Verify every supplied Tier-1 proof witness was genuinely consumed on a declared `Prop` theorem! -/
def allWitnessesConsumed (consumed : List CName) : List TheoremProofWitnessCore → Bool
  | [] => true
  | w :: rest => cNameInList w.declName consumed && allWitnessesConsumed consumed rest

/-! ### Pure First-Order `MetaIr` Step Interpreter (Fail-Closed on Impure Externs!) -/

/-- `MetaIr` mini-IR runtime register value (pure, first-order, zero `Lit.str`). -/
inductive CIrVal where
  | unit
  | bool (b : Bool)
  | expr (e : CExpr)
  deriving Inhabited

def irRegGet? (regs : Array CIrVal) (r : Nat) : Option CIrVal :=
  if h : r < regs.size then some regs[r] else none

def irRegSet? (regs : Array CIrVal) (r : Nat) (v : CIrVal) : Option (Array CIrVal) :=
  if h : r < regs.size then some (regs.set r v h) else none

/-- Checked `MetaIr` opcode `0x08` (`elabAddDecl`) helper:
    enforces boolean `isThmByte ∈ {0, 1}`, closedness, Defense 5, non-shadowing (`cEnvAdd?`),
    `tyE : Sort u` (with `u = 0` when `isThmByte == 1`), and `valE : tyE`! -/
def metaIrAddDecl (cfg : CMetaConfig) (env : CEnv) (isThmByte : Nat) (nm : CName)
    (tyE valE : CExpr) : Option CEnv :=
  if !(Nat.beq isThmByte 0 || Nat.beq isThmByte 1) then none
  else if isBannedCAxiomName nm || cExprMentionsBannedAxiom tyE ||
     cExprMentionsBannedAxiom valE || cHasLooseBVars tyE ||
     cHasLooseBVars valE || cHasFVar tyE || cHasFVar valE then none
  else match inferSortLvl? env [] cfg 1 tyE with
  | none => none
  | some tyLvl =>
    let propOk := if Nat.beq isThmByte 1 then
      match tyLvl with | .zero => true | _ => false
    else true
    if !propOk then none
    else match cInferTypeV2 env [] cfg 1 64 valE with
    | none => none
    | some vTy =>
      if !cIsDefEqV2 env [] cfg 1 48 vTy tyE then none
      else
        let ck := if Nat.beq isThmByte 1 then CConstKind.thm else CConstKind.defn false 1
        cEnvAdd? env {
          name := nm, kind := ck, isPrivate := false,
          levelParams := [], type := tyE, value? := some valE }

/-- Budget-bounded De Bruijn lift (fails closed BEFORE allocating > `rem` nodes or depth > `d`). -/
def cLiftBVarsBudget (delta cutoff : Nat) : Nat → Nat → CExpr → Option (CExpr × Nat)
  | 0, _, _ => none
  | _, 0, _ => none
  | d + 1, rem + 1, e =>
    match e with
    | .bvar i => some (if Nat.ble cutoff i then .bvar (i + delta) else .bvar i, rem)
    | .fvar _ | .sort _ | .const _ _ | .natLit _ => some (e, rem)
    | .app f0 a0 =>
      match cLiftBVarsBudget delta cutoff d rem f0 with
      | none => none
      | some (f1, rem1) =>
        match cLiftBVarsBudget delta cutoff d rem1 a0 with
        | none => none
        | some (a1, rem2) => some (.app f1 a1, rem2)
    | .lam n bi t0 b0 =>
      match cLiftBVarsBudget delta cutoff d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cLiftBVarsBudget delta (cutoff + 1) d rem1 b0 with
        | none => none
        | some (b1, rem2) => some (.lam n bi t1 b1, rem2)
    | .forallE n bi t0 b0 =>
      match cLiftBVarsBudget delta cutoff d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cLiftBVarsBudget delta (cutoff + 1) d rem1 b0 with
        | none => none
        | some (b1, rem2) => some (.forallE n bi t1 b1, rem2)
    | .letE n nd t0 v0 b0 =>
      match cLiftBVarsBudget delta cutoff d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cLiftBVarsBudget delta cutoff d rem1 v0 with
        | none => none
        | some (v1, rem2) =>
          match cLiftBVarsBudget delta (cutoff + 1) d rem2 b0 with
          | none => none
          | some (b1, rem3) => some (.letE n nd t1 v1 b1, rem3)
    | .proj s i x0 =>
      match cLiftBVarsBudget delta cutoff d rem x0 with
      | none => none
      | some (x1, rem1) => some (.proj s i x1, rem1)

/-- Budget-bounded De Bruijn instantiation for `MetaIr` `0x07` (`exprInstantiate1`),
    failing closed BEFORE materializing > `rem` AST nodes or depth > `d`
    (blocks both multi-step `2^k` and single-step `4096 × 4096` AST DoS!). -/
def cInst1AtBudget (depth : Nat) (arg : CExpr) : Nat → Nat → CExpr → Option (CExpr × Nat)
  | 0, _, _ => none
  | _, 0, _ => none
  | d + 1, rem + 1, e =>
    match e with
    | .bvar i =>
      if Nat.beq i depth then cLiftBVarsBudget depth 0 (d + 1) (rem + 1) arg
      else if Nat.blt depth i then some (.bvar (i - 1), rem)
      else some (.bvar i, rem)
    | .fvar _ | .sort _ | .const _ _ | .natLit _ => some (e, rem)
    | .app f0 a0 =>
      match cInst1AtBudget depth arg d rem f0 with
      | none => none
      | some (f1, rem1) =>
        match cInst1AtBudget depth arg d rem1 a0 with
        | none => none
        | some (a1, rem2) => some (.app f1 a1, rem2)
    | .lam n bi t0 b0 =>
      match cInst1AtBudget depth arg d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cInst1AtBudget (depth + 1) arg d rem1 b0 with
        | none => none
        | some (b1, rem2) => some (.lam n bi t1 b1, rem2)
    | .forallE n bi t0 b0 =>
      match cInst1AtBudget depth arg d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cInst1AtBudget (depth + 1) arg d rem1 b0 with
        | none => none
        | some (b1, rem2) => some (.forallE n bi t1 b1, rem2)
    | .letE n nd t0 v0 b0 =>
      match cInst1AtBudget depth arg d rem t0 with
      | none => none
      | some (t1, rem1) =>
        match cInst1AtBudget depth arg d rem1 v0 with
        | none => none
        | some (v1, rem2) =>
          match cInst1AtBudget (depth + 1) arg d rem2 b0 with
          | none => none
          | some (b1, rem3) => some (.letE n nd t1 v1 b1, rem3)
    | .proj s i x0 =>
      match cInst1AtBudget depth arg d rem x0 with
      | none => none
      | some (x1, rem1) => some (.proj s i x1, rem1)

/-- Execute a binary `MetaIr` callback program against live `(CEnv, CMetaConfig)` —
    fail-closed on OOB registers, non-closed `0x01`, non-bool `isThmByte`, missing `tyE : Sort u`,
    shadowing `0x08`, and ALL unknown / impure extern opcodes! -/
def runMetaIrSteps (cfg : CMetaConfig) : Nat → Cursor → CEnv → Array CIrVal → Option CEnv
  | 0, _, _, _ => none
  | f + 1, c, env, regs =>
    match readByte? c with
    | none => none
    | some (0x0A, cEnd) =>
      if Nat.beq cEnd.pos cEnd.buf.size then some env else none
    | some (0x01, c1) => -- constExpr dst expr
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match decodeCExprWireAux 512 c2 with
        | none => none
        | some (e, c3) =>
          if cExprMentionsBannedAxiom e || cHasLooseBVars e || cHasFVar e then none
          else match irRegSet? regs dst (.expr e) with
          | none => none
          | some regs1 => runMetaIrSteps cfg f c3 env regs1
    | some (0x02, c1) => -- whnf dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet? regs src with
          | some (.expr e) =>
            match irRegSet? regs dst (.expr (cWhnfV2 env [] cfg 24 e)) with
            | none => none
            | some regs1 => runMetaIrSteps cfg f c3 env regs1
          | _ => none
    | some (0x03, c1) => -- inferType dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet? regs src with
          | some (.expr e) =>
            match cInferTypeV2 env [] cfg 1 64 e with
            | some ty =>
              match irRegSet? regs dst (.expr ty) with
              | none => none
              | some regs1 => runMetaIrSteps cfg f c3 env regs1
            | none => none
          | _ => none
    | some (0x04, c1) => -- isExprDefEq dst r1 r2
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (r1, c3) =>
          match readByte? c3 with
          | none => none
          | some (r2, c4) =>
            match irRegGet? regs r1, irRegGet? regs r2 with
            | some (.expr e1), some (.expr e2) =>
              let ok := cIsDefEqV2 env [] cfg 1 48 e1 e2
              match irRegSet? regs dst (.bool ok) with
              | none => none
              | some regs1 => runMetaIrSteps cfg f c4 env regs1
            | _, _ => none
    | some (0x05, c1) => -- simpMainCore dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet? regs src with
          | some (.expr e) =>
            match cSimpV2 env [] cfg [] 1 24 [] e with
            | none => none
            | some res =>
              match irRegSet? regs dst (.expr res.expr) with
              | none => none
              | some regs1 => runMetaIrSteps cfg f c3 env regs1
          | _ => none
    | some (0x06, c1) => -- exprEqual dst r1 r2
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (r1, c3) =>
          match readByte? c3 with
          | none => none
          | some (r2, c4) =>
            match irRegGet? regs r1, irRegGet? regs r2 with
            | some (.expr e1), some (.expr e2) =>
              match irRegSet? regs dst (.bool (cExprEq e1 e2)) with
              | none => none
              | some regs1 => runMetaIrSteps cfg f c4 env regs1
            | _, _ => none
    | some (0x07, c1) => -- exprInstantiate1 dst bodyR argR (depth/node bounded against 2^k AST DoS!)
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (bR, c3) =>
          match readByte? c3 with
          | none => none
          | some (aR, c4) =>
            match irRegGet? regs bR, irRegGet? regs aR with
            | some (.expr bE), some (.expr aE) =>
              match cInst1AtBudget 0 aE 512 4096 bE with
              | none => none
              | some (instE, _) =>
                match irRegSet? regs dst (.expr instE) with
                | none => none
                | some regs1 => runMetaIrSteps cfg f c4 env regs1
            | _, _ => none
    | some (0x08, c1) => -- elabAddDecl isThm name typeR valR
      match readByte? c1 with
      | none => none
      | some (isThmByte, c2) =>
        match decodeCNameWireAux 64 c2 with
        | none => none
        | some (nm, c3) =>
          match readByte? c3 with
          | none => none
          | some (tyR, c4) =>
            match readByte? c4 with
            | none => none
            | some (valR, c5) =>
              match irRegGet? regs tyR, irRegGet? regs valR with
              | some (.expr tyE), some (.expr valE) =>
                match metaIrAddDecl cfg env isThmByte nm tyE valE with
                | none => none
                | some env1 => runMetaIrSteps cfg f c5 env1 regs
              | _, _ => none
    | some (0x09, c1) => -- assertTrue reg
      match readByte? c1 with
      | none => none
      | some (r, c2) =>
        match irRegGet? regs r with
        | some (.bool true) => runMetaIrSteps cfg f c2 env regs
        | _ => none
    | _ => none -- Fail-closed on all unknown & impure extern opcodes!

def runCircuitMetaIr (cfg : CMetaConfig) (env : CEnv) (irBytes : ByteArray) : Option CEnv :=
  let c0 : Cursor := { buf := irBytes, pos := 0 }
  match readByte? c0 with
  | none => none
  | some (numRegs, c1) =>
    if Nat.blt 32 numRegs then none
    else runMetaIrSteps cfg (irBytes.size + 1) c1 env (Array.replicate numRegs CIrVal.unit)

/-! ## Section 10: Post-Elab Defense 5, Module Visibility & Canonical Output Commitment -/

def cExprMentionsPrivate (env : CEnv) : CExpr → Bool
  | .const nm _ =>
    match cEnvFind? env nm with
    | some ce => ce.isPrivate
    | none => false
  | .app f a => cExprMentionsPrivate env f || cExprMentionsPrivate env a
  | .lam _ _ t b => cExprMentionsPrivate env t || cExprMentionsPrivate env b
  | .forallE _ _ t b => cExprMentionsPrivate env t || cExprMentionsPrivate env b
  | .letE _ _ t v b =>
    cExprMentionsPrivate env t || cExprMentionsPrivate env v || cExprMentionsPrivate env b
  | .proj sNm _ s =>
    let sPriv := match cEnvFind? env sNm with | some ce => ce.isPrivate | none => false
    sPriv || cExprMentionsPrivate env s
  | _ => false

/-- Check that `env.consts[i].name` does not appear anywhere earlier in `env.consts[0..i)`. -/
def checkNoPriorConstName (cs : Array CConstEntry) (nm : CName) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < cs.size then
      !cNameEq cs[k].name nm && checkNoPriorConstName cs nm k
    else true

def checkNoPriorStructName (ss : Array CStructMeta) (nm : CName) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < ss.size then
      !cNameEq ss[k].structNm nm && checkNoPriorStructName ss nm k
    else true

def checkStructFieldsPost (env : CEnv) (isPublicStruct : Bool) : List (List Nat × CExpr) → Bool
  | [] => true
  | (_, fTy) :: rest =>
    !cExprMentionsBannedAxiom fTy &&
    (!isPublicStruct || !cExprMentionsPrivate env fTy) &&
    checkStructFieldsPost env isPublicStruct rest

def checkPostElabStructsAux (env : CEnv) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i =>
    if h : i < env.structs.size then
      let sm := env.structs[i]
      if !checkNoPriorStructName env.structs sm.structNm i then false
      else match cEnvFind? env sm.structNm with
      | none => false
      | some sCe =>
        checkStructFieldsPost env (!sCe.isPrivate) sm.fields &&
        checkPostElabStructsAux env r (i + 1)
    else true

/-- Post-elaboration Pollack Defense 5 + strict axiom allowlist + non-shadowing uniqueness +
    Lean 4.37 public/private visibility confinement (covering `ce.type`, public `.defn` `ce.value?`,
    and `env.structs` field types!). -/
def checkPostElabEnvAux (env : CEnv) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i =>
    if h : i < env.consts.size then
      let ce := env.consts[i]
      let axOk : Bool := match ce.kind with
        | .axio => isPreludeAxiomEntry ce
        | _ => true
      let valOk : Bool := match ce.value? with
        | none => true
        | some v =>
          !cExprMentionsBannedAxiom v &&
          (match ce.kind with
           | .defn _ _ => ce.isPrivate || !cExprMentionsPrivate env v
           | _ => true)
      !isBannedCAxiomName ce.name &&
      checkNoPriorConstName env.consts ce.name i &&
      axOk &&
      !cExprMentionsBannedAxiom ce.type &&
      (ce.isPrivate || !cExprMentionsPrivate env ce.type) &&
      valOk &&
      checkPostElabEnvAux env r (i + 1)
    else true

def checkPostElabEnv (env : CEnv) : Bool :=
  checkPostElabEnvAux env env.consts.size 0 &&
  checkPostElabStructsAux env env.structs.size 0

/-- Fail-closed canonical output serializer for a `CConstEntry` including FULL metadata
    (`isPrivate`, `.defn` `reducible`+`height`, `.induct` `numParams`+`ctors`,
    `.ctor` `indNm`+`numParams`+`numFields`, `.recr` `indNm`, ZERO `0xFF` truncation!).
    Note: in Phase 4, `kind = 2` (`ixonEnv`) and `kind = 3` (`singleConst`) hash these canonical
    `CConstEntry` encodings; full `IxonLiteV6` constant/Merkle cutover is tracked for Phase 5. -/
def encodeConstEntryCanon? (ce : CConstEntry) : Option ByteArray :=
  let kindBytes : ByteArray := match ce.kind with
    | .axio => ByteArray.empty.push 0
    | .defn isRed h => pushU64LEBytes ((ByteArray.empty.push 1).push (if isRed then 1 else 0)) h
    | .thm => ByteArray.empty.push 2
    | .opaq => ByteArray.empty.push 3
    | .induct nP ctors =>
      baAppend (pushU64LEBytes (ByteArray.empty.push 5) nP) (encodeCNameListCanon ctors)
    | .ctor indNm nP nF =>
      pushU64LEBytes (pushU64LEBytes (baAppend (ByteArray.empty.push 6) (encodeCNameCanon indNm)) nP) nF
    | .recr indNm => baAppend (ByteArray.empty.push 7) (encodeCNameCanon indNm)
  match encodeCExprCanon? ce.type with
  | none => none
  | some encTy =>
    let b0 := kindBytes.push (if ce.isPrivate then 1 else 0)
    let b1 := baAppend b0 (encodeCNameCanon ce.name)
    let b2 := baAppend b1 (encodeCNameListCanon ce.levelParams)
    let b3 := baAppend b2 encTy
    match ce.value? with
    | none => some (b3.push 0)
    | some v =>
      match encodeCExprCanon? v with
      | none => none
      | some encV => some (baAppend (b3.push 1) encV)

def encodeCEnvCanonAux? (cs : Array CConstEntry) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | r + 1, i, acc =>
    if h : i < cs.size then
      match encodeConstEntryCanon? cs[i] with
      | none => none
      | some enc => encodeCEnvCanonAux? cs r (i + 1) (baAppend acc enc)
    else some acc

def encodeCEnvCanon? (env : CEnv) : Option ByteArray :=
  encodeCEnvCanonAux? env.consts env.consts.size 0 (pushU64LEBytes ByteArray.empty env.consts.size)

/-- Canonical `B2M16` `alphaEnv` output commitment (`kind = 1`, fail-closed). -/
def computeEnvOutputAddr? (env : CEnv) : Option ByteArray :=
  match encodeCEnvCanon? env with
  | none => none
  | some enc => some (AddressV1.b2m16Pure enc).hash

def collectConstLeafAddrsAux? (cs : Array CConstEntry) : Nat → Nat → List ByteArray → Option (List ByteArray)
  | 0, _, acc => some acc
  | r + 1, i, acc =>
    if h : i < cs.size then
      match encodeConstEntryCanon? cs[i] with
      | none => none
      | some enc =>
        let leaf := (AddressV1.b2m16Pure enc).hash
        collectConstLeafAddrsAux? cs r (i + 1) (leaf :: acc)
    else some acc

/-- Canonical `Ix 1.0` `MerkleV1` root over sorted per-constant canonical `B2M16` addresses
    (`kind = 2` `ixonEnv`, fail-closed). -/
def computeEnvMerkleRootV1? (env : CEnv) : Option ByteArray :=
  match collectConstLeafAddrsAux? env.consts env.consts.size 0 [] with
  | none => none
  | some leaves => merkleRootCanonicalV1Core leaves

def cEnvFindIndexAux (cs : Array CConstEntry) (nm : CName) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if h : k < cs.size then
      if cNameEq cs[k].name nm then some k else cEnvFindIndexAux cs nm k
    else none

/-- Canonical `B2M16` single-constant commitment (`kind = 3` `singleConst`, fail-closed, `P1-1`):
    requires an explicit authenticated `targetConstName?`, confirms `targetConstName` is declared
    in `modAst.decls`, is a user constant added at index `≥ baseSize`, and is non-private! -/
def computeSingleConstAddr? (baseSize : Nat) (modAst : SModule)
    (targetConstName? : Option CName) (env : CEnv) : Option ByteArray :=
  match targetConstName? with
  | none => none
  | some targetNm =>
    if !modAst.decls.any (fun d => cNameEq (mkCSimple d.name) targetNm) then none
    else match cEnvFindIndexAux env.consts targetNm env.consts.size with
    | none => none
    | some idx =>
      if Nat.blt idx baseSize then none
      else if h : idx < env.consts.size then
        let ce := env.consts[idx]
        if ce.isPrivate then none
        else match encodeConstEntryCanon? ce with
        | none => none
        | some enc => some (AddressV1.b2m16Pure enc).hash
      else none

/-- Dispatch canonical output address check strictly by `ec.kind` (`1=alphaEnv`, `2=ixonEnv`, `3=singleConst`). -/
def computeKindOutputAddr? (kind baseSize : Nat) (modAst : SModule)
    (targetConstName? : Option CName) (finalEnv : CEnv) : Option ByteArray :=
  if Nat.beq kind 1 then computeEnvOutputAddr? finalEnv
  else if Nat.beq kind 2 then computeEnvMerkleRootV1? finalEnv
  else if Nat.beq kind 3 then computeSingleConstAddr? baseSize modAst targetConstName? finalEnv
  else none

/-! ## Section 11: Unified Witness-Ingress Entrypoint (`verifyElabV2MutableEntry`) -/

/-- Decode `"IXE2"` witness envelope and run the complete `VerifyElabV2` + `MetaCore` v2 +
    `SimpV2` + `MetaIr` verification pipeline. Returns `true` iff every check passes. -/
def verifyElabV2Core
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
    (witnessBytes : Array Nat) : Bool :=
  let witBa := sliceToByteArray witnessBytes 0 witnessBytes.size
  -- Envelope header: magic "IXE2" (0x49, 0x58, 0x45, 0x32) + mode (0 | 1 | 2)
  if Nat.blt witBa.size 5 then false
  else if !(Nat.beq (baGetNat witBa 0) 0x49 && Nat.beq (baGetNat witBa 1) 0x58 &&
            Nat.beq (baGetNat witBa 2) 0x45 && Nat.beq (baGetNat witBa 3) 0x32) then false
  else
    let mode := baGetNat witBa 4
    if !Nat.blt mode 3 then false
    else
      let c0 : Cursor := { buf := witBa, pos := 5 }
      -- 1. Read & authenticate `claimBytes` against public 16-word `ElabClaimV2.commitV2`!
      match readU32LE? c0 with
      | none => false
      | some (claimLen, c1) =>
        match readExactBytes? c1 claimLen with
        | none => false
        | some (claimBytes, c2) =>
          let claimDigest := (AddressV1.b2m16Pure claimBytes).hash
          if !digestMatchesWords16 claimDigest d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 then
            false
          else match decodeElabClaimV2Core? claimBytes with
          | none => false
          | some ec =>
            -- P0-4: Enforce Defense 2 on `moduleName` and fail closed on unauthenticated
            -- `importsAddr?` / `syntaxAddr?` / `exportsAddr?` (incl. `exportsAddr?` on `singleConst`!).
            if !validateUtf8SourceSafeBytes ec.moduleName ||
               ec.importsAddr?.isSome || ec.syntaxAddr?.isSome || ec.exportsAddr?.isSome then
              false
            else
            -- 2. Read & authenticate `srcBytes` against `ec.sourceAddr` + Pollack Defense 2!
            match readU32LE? c2 with
            | none => false
            | some (srcLen, c3) =>
              match readExactBytes? c3 srcLen with
              | none => false
              | some (srcBytes, c4) =>
                if !baEq (AddressV1.b2m16Pure srcBytes).hash ec.sourceAddr then false
                else
                  let srcList := byteArrayToListNat srcBytes
                  if !validateUtf8SourceSafeBytes srcList then false
                  else
                    -- 3. Read optional `ProofWitnessBundleV2` (fail-closed on none/some mismatch!)
                    match readByte? c4 with
                    | none => false
                    | some (hasWb, c5) =>
                      let wbRes : Option (Option (List TheoremProofWitnessCore) × Cursor) :=
                        if Nat.beq hasWb 0 then some (none, c5)
                        else if Nat.beq hasWb 1 then
                          match decodeWitnessBundle? c5 with
                          | some (ws, c6) => some (some ws, c6)
                          | none => none
                        else none
                      match wbRes with
                      | none => false
                      | some (wb?, c6) =>
                        let wbAuthOk : Bool :=
                          match ec.proofWitness?, wb? with
                          | some expWit, some ws => validateProofWitnessBundleCore ws expWit
                          | none, none => true
                          | _, _ => false
                        if !wbAuthOk then false
                        else
                          -- 4. Read optional paired `ClaimV1` target bytes (required iff mode == 1)
                          match readByte? c6 with
                          | none => false
                          | some (hasTarget, c7) =>
                            let targetRes : Option (Option ByteArray × Cursor) :=
                              if Nat.beq hasTarget 0 then some (none, c7)
                              else if Nat.beq hasTarget 1 then
                                match readU32LE? c7 with
                                | none => none
                                | some (tLen, c7a) =>
                                  match readExactBytes? c7a tLen with
                                  | some (tBa, c7b) => some (some tBa, c7b)
                                  | none => none
                              else none
                            match targetRes with
                            | none => false
                            | some (targetClaim?, c8) =>
                              -- 5. Read optional `MetaIr` bytecode (allowed iff mode == 2)
                              match readByte? c8 with
                              | none => false
                              | some (hasIr, c9) =>
                                let irRes : Option (Option ByteArray × Cursor) :=
                                  if Nat.beq hasIr 0 then some (none, c9)
                                  else if Nat.beq hasIr 1 then
                                    match readU32LE? c9 with
                                    | none => none
                                    | some (irLen, c9a) =>
                                      match readExactBytes? c9a irLen with
                                      | some (irBa, c9b) => some (some irBa, c9b)
                                      | none => none
                                  else none
                                match irRes with
                                | none => false
                                | some (metaIr?, c10) =>
                                  -- P1-1: For `kind = 3` (`singleConst`), require explicit
                                  -- authenticated `targetConstName` right before EOF!
                                  let targetNameRes : Option (Option CName × Cursor) :=
                                    if Nat.beq ec.kind 3 then
                                      match decodeCNameWireAux 64 c10 with
                                      | some (tNm, c11) => some (some tNm, c11)
                                      | none => none
                                    else some (none, c10)
                                  match targetNameRes with
                                  | none => false
                                  | some (targetConstName?, cEnd) =>
                                  -- Enforce exact EOF (zero trailing garbage!) & mode constraints
                                  if !Nat.beq cEnd.pos witBa.size then false
                                  else if Nat.beq mode 1 && targetClaim?.isNone then false
                                  else if !Nat.beq mode 1 && targetClaim?.isSome then false
                                  else if !Nat.beq mode 2 && metaIr?.isSome then false
                                  else
                                    -- 6. Parse module + safe `set_option` allowlist + Defenses 1–5
                                    match parseCircuitModule srcList with
                                    | none => false
                                    | some modAst =>
                                      -- P0-4: Fail closed on non-empty `modAst.imports` (no import bundle!)
                                      -- and require non-empty `ec.moduleName` on Lean 4.37 `module` files!
                                      if !modAst.imports.isEmpty then false
                                      else if modAst.isModuleFile && ec.moduleName.isEmpty then false
                                      else
                                        let metaCfg : CMetaConfig := {
                                          transparency := 2
                                          respectTransparency := modAst.respectTrans
                                        }
                                        if Nat.beq ec.kind 0 then
                                          -- `parseOnly`: forbids seedPrelude/proofWitness?/mode!=0;
                                          -- commits strictly to canonical parsed `SModule` AST!
                                          if ec.seedPrelude || ec.proofWitness?.isSome ||
                                             !Nat.beq mode 0 then false
                                          else baEq (computeParsedModuleAddr modAst) ec.outputAddr
                                        else
                                          let baseEnv := if ec.seedPrelude then seedCircuitPrelude {} else {}
                                          match elabDeclList metaCfg wb? modAst.decls baseEnv [] with
                                          | none => false
                                          | some (elabEnv0, consumed) =>
                                            let allConsOk := match wb? with
                                              | none => true
                                              | some ws => allWitnessesConsumed consumed ws
                                            if !allConsOk then false
                                            else
                                              let envAfterIr? := match metaIr? with
                                                | none => some elabEnv0
                                                | some irBa => runCircuitMetaIr metaCfg elabEnv0 irBa
                                              match envAfterIr? with
                                              | none => false
                                              | some finalEnv =>
                                                if !checkPostElabEnv finalEnv then false
                                                else
                                                  match computeKindOutputAddr? ec.kind baseEnv.consts.size modAst targetConstName? finalEnv with
                                                  | none => false
                                                  | some outDigest =>
                                                    if !baEq outDigest ec.outputAddr then false
                                                    else match targetClaim? with
                                                      | none => true
                                                      | some tBa =>
                                                        validatePairedClaimV1Core ec
                                                          pinnedPairedSpecDigest
                                                          pinnedPairedBindingDigest tBa

/-- **Primary `IxCCAiur.Mutable` Circuit Entrypoint (`verifyElabV2MutableEntry`):**
    - Public inputs: `d0..d15` (`16 × u32` LE words of `ElabClaimV2.commitV2`).
    - Private witness: `witnessBytes : Array Nat` (ingested via `WitnessIO` channels
      `"elab.witness.len"` & `"elab.witness.byte"`).
    - Output: `1` (ACCEPT) or `0` (REJECT). -/
def verifyElabV2MutableEntry
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat)
    (witnessBytes : Array Nat) : Nat :=
  if verifyElabV2Core d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 witnessBytes
  then 1 else 0

/-! ## Section 12: Canonical Host Encoders & End-to-End Test Cases (Positive + Negative Controls) -/

def encodeVarNatHost : Nat → ByteArray
  | n =>
    let rec go : Nat → Nat → ByteArray → ByteArray
      | 0, _, acc => acc
      | f + 1, v, acc =>
        if Nat.blt v 128 then acc.push (UInt8.ofNat v)
        else go f (v / 128) (acc.push (UInt8.ofNat (128 + v % 128)))
    go 10 n ByteArray.empty

def encodeElabClaimV2Core (ec : ElabClaimV2Core) : ByteArray :=
  let flags : Nat :=
    (if ec.seedPrelude then 1 else 0) +
    (if ec.importsAddr?.isSome then 2 else 0) +
    (if ec.syntaxAddr?.isSome then 4 else 0) +
    (if ec.exportsAddr?.isSome then 8 else 0) +
    (if ec.proofWitness?.isSome then 32 else 0)
  let b0 := listNatToByteArray [0xE8, 0x0B, 0x00, 0x07, 0x03, ec.kind, flags]
  let b1 := baAppend (baAppend b0 ec.sourceAddr) ec.outputAddr
  let b2 := match ec.importsAddr? with | some a => baAppend b1 a | none => b1
  let b3 := match ec.syntaxAddr? with | some a => baAppend b2 a | none => b2
  let b4 := match ec.exportsAddr? with | some a => baAppend b3 a | none => b3
  let b5 := match ec.proofWitness? with | some a => baAppend b4 a | none => b4
  baAppend (baAppend b5 (encodeVarNatHost ec.moduleName.length)) (listNatToByteArray ec.moduleName)

def encodeWitnessBundleCore (ws : List TheoremProofWitnessCore) : ByteArray :=
  let rec go : List TheoremProofWitnessCore → ByteArray → ByteArray
    | [], acc => acc
    | w :: rest, acc =>
      let b1 := baAppend acc (encodeCNameWire w.declName)
      let b2 := baAppend b1 (encodeCNameListWire w.levelParams)
      let b3 := baAppend b2 w.witnessDigest
      let b4 := baAppend b3 ((encodeCExprWire? w.proofTerm).getD ByteArray.empty)
      go rest b4
  go ws (pushU32LEBytes ByteArray.empty ws.length)

def packWitnessEnvelopeV2 (mode : Nat) (claimBytes srcBytes : ByteArray)
    (wb? : Option (List TheoremProofWitnessCore) := none)
    (targetClaim? : Option ByteArray := none)
    (metaIr? : Option ByteArray := none)
    (targetConstName? : Option CName := none) : Array Nat :=
  let b0 := listNatToByteArray [0x49, 0x58, 0x45, 0x32, mode]
  let b1 := baAppend (pushU32LEBytes b0 claimBytes.size) claimBytes
  let b2 := baAppend (pushU32LEBytes b1 srcBytes.size) srcBytes
  let b3 := match wb? with
    | none => b2.push 0
    | some ws => baAppend (b2.push 1) (encodeWitnessBundleCore ws)
  let b4 := match targetClaim? with
    | none => b3.push 0
    | some tBa => baAppend (pushU32LEBytes (b3.push 1) tBa.size) tBa
  let b5 := match metaIr? with
    | none => b4.push 0
    | some irBa => baAppend (pushU32LEBytes (b4.push 1) irBa.size) irBa
  let b6 := match targetConstName? with
    | none => b5
    | some nm => baAppend b5 (encodeCNameWire nm)
  Array.mk (byteArrayToListNat b6)

def digestToWords16 (d : ByteArray) : Array Nat :=
  #[readWord32LE d 0, readWord32LE d 1, readWord32LE d 2, readWord32LE d 3,
    readWord32LE d 4, readWord32LE d 5, readWord32LE d 6, readWord32LE d 7,
    readWord32LE d 8, readWord32LE d 9, readWord32LE d 10, readWord32LE d 11,
    readWord32LE d 12, readWord32LE d 13, readWord32LE d 14, readWord32LE d 15]

def evalEntryWithWords (words : Array Nat) (wit : Array Nat) : Nat :=
  verifyElabV2MutableEntry
    (arrGetNat words 0) (arrGetNat words 1) (arrGetNat words 2) (arrGetNat words 3)
    (arrGetNat words 4) (arrGetNat words 5) (arrGetNat words 6) (arrGetNat words 7)
    (arrGetNat words 8) (arrGetNat words 9) (arrGetNat words 10) (arrGetNat words 11)
    (arrGetNat words 12) (arrGetNat words 13) (arrGetNat words 14) (arrGetNat words 15)
    wit

/-- Host-only helper to build a valid `TheoremProofWitnessCore`. -/
def mkWitnessCore (declName : CName) (proofTerm : CExpr) : TheoremProofWitnessCore :=
  { declName, levelParams := [], proofTerm
    witnessDigest := (witnessTermDigestCore? declName [] proofTerm).getD zeroAddr64Core }

/-- Host-only helper to compute bundle digest for fixtures. -/
def computeBundleDigestHost (ws : List TheoremProofWitnessCore) : ByteArray :=
  (computeBundleDigestCore? ws).getD zeroAddr64Core

/-- Host-only helper to compute `alphaEnv` output address for fixtures. -/
def computeEnvOutputAddrHost (env : CEnv) : ByteArray :=
  (computeEnvOutputAddr? env).getD zeroAddr64Core

/-- Host-only helper to compute canonical `MerkleV1` root for `ixonEnv` fixtures. -/
def computeEnvMerkleRootHost (env : CEnv) : ByteArray :=
  (computeEnvMerkleRootV1? env).getD zeroAddr64Core

/-- Encode an unconditional `ClaimV1.checkEnv` (198 B) for paired Mode 1 tests. -/
def encodePairedCheckEnv (specAddr bindAddr rootAddr : ByteArray) : ByteArray :=
  let hdr := listNatToByteArray [0xE5, 0x00, 0x06, 0x03]
  let b1 := baAppend (baAppend hdr specAddr) bindAddr
  let b2 := baAppend (b1.push 0x00) rootAddr
  b2.push 0x00

/-- Build a closed nested lambda chain of depth `k` ending at `leaf` (`5*k + 9` bytes on wire!). -/
def mkDeepLamExpr : Nat → CExpr → CExpr
  | 0, leaf => leaf
  | k + 1, leaf => .lam .anon 0 (.sort .zero) (mkDeepLamExpr k leaf)

/-- **Test Case 1 (Tier-1 `Prop` Proof + `def` Value + Safe `set_option`):**
    ```lean
    set_option backward.isDefEq.respectTransparency false
    def myId (n : Nat) : Nat := n
    theorem nat_self_eq (n : Nat) : n = n := by ring
    ```
    Tier-1 skips `by ring`, certifies `∀ n : Nat, n = n : Prop` + `def myId` deterministically,
    authenticates `ProofWitnessBundleV2`, AND kernel-typechecks `fun n : Nat => Eq.refl Nat n`! -/
def testCase1Fixture : Array Nat × Array Nat :=
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let thmNm := mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)
  let wit := mkWitnessCore thmNm proofTerm
  let wb := [wit]
  let wbDigest := computeBundleDigestHost wb
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
  let (envOut, _) := (elabDeclList metaCfg (some wb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let outAddr := computeEnvOutputAddrHost envOut
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some wbDigest,
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  let claimDigest := (AddressV1.b2m16Pure claimBytes).hash
  (digestToWords16 claimDigest, packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Test Case 1b (Paired Mode 1: Tier-1 `ElabClaimV2` `ixonEnv` Canonical `MerkleV1` Root ↔ Unconditional `ClaimV1.checkEnv`):** -/
def testCase1PairedFixture : Array Nat × Array Nat :=
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let thmNm := mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)
  let wb := [mkWitnessCore thmNm proofTerm]
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let (envOut, _) := (elabDeclList { transparency := 2, respectTransparency := false }
    (some wb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let outAddr := computeEnvMerkleRootHost envOut
  let ec : ElabClaimV2Core := {
    kind := 2, seedPrelude := true, -- ixonEnv -> canonical MerkleV1 root
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "Tier1Paired".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  let targetBytes := encodePairedCheckEnv pinnedPairedSpecDigest pinnedPairedBindingDigest outAddr
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 1 claimBytes srcBytes (some wb) (some targetBytes))

/-- **Test Case 2 (Multi-Decl Module with `MetaCore` v2 + `SimpV2` Tactics + `inductive`/`structure` + `MetaIr`):**
    Exercises `inductive`, `structure`, `def`, `rfl`, `intro`, `exact`, `simp [h]` (cycle-free
    kernel-verified proof-producing `cSimpV2`), AND a real `MetaIr` callback sequence! -/
def testCase2Fixture : Array Nat × Array Nat :=
  let srcStr :=
    "inductive Color : Type where\n" ++
    "  | red : Color\n" ++
    "  | blue : Color\n" ++
    "structure Box where\n" ++
    "  val : Nat\n" ++
    "def unbox (b : Box) : Nat := b.val\n" ++
    "theorem id_rfl (n : Nat) : n = n := by\n" ++
    "  rfl\n" ++
    "theorem box_intro_exact : forall (b : Box), b.val = b.val := by\n" ++
    "  intro b\n" ++
    "  exact Eq.refl Nat b.val\n" ++
    "theorem simp_eq_hyp (a b : Nat) (h : a = b) : unbox (Box.mk a) = b := by\n" ++
    "  simp [h]\n"
  let srcBytes := srcStr.toUTF8
  let cUnbox := CExpr.const (mkCSimple (byteArrayToListNat "unbox".toUTF8)) []
  let cBoxMk := CExpr.const (mkCStr2 (byteArrayToListNat "Box".toUTF8) bMk) []
  let e0 : CExpr := .app cUnbox (.app cBoxMk (.natLit 42))
  let e2 : CExpr := .natLit 42
  let addNm := mkCSimple (byteArrayToListNat "metaIrFortyTwo".toUTF8)
  let irBytes : ByteArray :=
    let b := ByteArray.empty.push 6 -- 6 regs
    let b := baAppend (b.push 0x01 |>.push 0) ((encodeCExprWire? e0).getD ByteArray.empty)
    let b := b.push 0x02 |>.push 1 |>.push 0
    let b := baAppend (b.push 0x01 |>.push 2) ((encodeCExprWire? e2).getD ByteArray.empty)
    let b := b.push 0x04 |>.push 3 |>.push 1 |>.push 2
    let b := b.push 0x09 |>.push 3
    let b := b.push 0x05 |>.push 4 |>.push 0
    let b := b.push 0x03 |>.push 5 |>.push 4
    let b := baAppend (b.push 0x08 |>.push 0) (encodeCNameWire addNm) |>.push 5 |>.push 4
    b.push 0x0A
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := true, imports := [], options := [], decls := [] }
  let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
  let (env0, _) := (elabDeclList metaCfg none modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let envOut := (runCircuitMetaIr metaCfg env0 irBytes).getD env0
  let outAddr := computeEnvOutputAddrHost envOut
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "MetaV2SimpIr".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  let claimDigest := (AddressV1.b2m16Pure claimBytes).hash
  (digestToWords16 claimDigest, packWitnessEnvelopeV2 2 claimBytes srcBytes none none (some irBytes))

/-- **Negative Control A:** Wrong `ElabClaimV2.outputAddr` digest → REJECT (`0`)! -/
def negControlWrongOutputDigest : Array Nat × Array Nat :=
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let wb := [mkWitnessCore (mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)) proofTerm]
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := (AddressV1.b2m16Pure "forged-wrong-output".toUTF8).hash,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control B:** Tampered Tier-1 proof witness (altered proof term vs committed digest) → REJECT (`0`)! -/
def negControlTamperedWitness : Array Nat × Array Nat :=
  let (words, _) := testCase1Fixture
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let honestProof : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let forgedProof : CExpr := .natLit 999
  let thmNm := mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)
  let honestWb := [mkWitnessCore thmNm honestProof]
  let tamperedWb := [{ declName := thmNm, levelParams := [], proofTerm := forgedProof,
                       witnessDigest := (witnessTermDigestCore? thmNm [] honestProof).getD zeroAddr64Core }]
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let (envOut, _) := (elabDeclList { transparency := 2, respectTransparency := false }
    (some honestWb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envOut,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost honestWb),
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (words, packWitnessEnvelopeV2 0 claimBytes srcBytes (some tamperedWb))

/-- **Negative Control C:** `sorryAx` injection inside Tier-1 proof witness (Defense 5) with valid
    self-consistent `outputAddr` → REJECT (`0`)! -/
def negControlSorryAxInjection : Array Nat × Array Nat :=
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let sorryProof : CExpr := .lam (mkCSimple [110]) 0 cNat (.const (mkCSimple bSorryAx) [])
  let thmNm := mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)
  let sorryWb := [mkWitnessCore thmNm sorryProof]
  -- Valid non-dummy would-be `outputAddr` (myId + nat_self_eq with sorryProof):
  let envBase := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "myId".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat cNat,
    value? := some (.lam (mkCSimple [110]) 0 cNat (.bvar 0)) }
  let envWouldBe := cEnvAdd envBase {
    name := thmNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat (mkEqExpr (.succ .zero) cNat (.bvar 0) (.bvar 0)),
    value? := some sorryProof }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost sorryWb),
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some sorryWb))

/-- **Negative Control D:** `by sorry` smuggling inside witnessed theorem body (valid `outputAddr`) → REJECT (`0`)! -/
def negControlBySorrySmuggle : Array Nat × Array Nat :=
  let srcStr := "theorem sneaky (n : Nat) : n = n := by sorry"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let thmNm := mkCSimple (byteArrayToListNat "sneaky".toUTF8)
  let wb := [mkWitnessCore thmNm proofTerm]
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := thmNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat (mkEqExpr (.succ .zero) cNat (.bvar 0) (.bvar 0)),
    value? := some proofTerm }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "Sneaky".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control E:** `proofWitness?` smuggled onto a `def` (valid `outputAddr`) → REJECT (`0`)! -/
def negControlWitnessOnDef : Array Nat × Array Nat :=
  let srcStr := "def evilDef (n : Nat) : Nat := n"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let defNm := mkCSimple (byteArrayToListNat "evilDef".toUTF8)
  let witTerm : CExpr := .lam (mkCSimple [110]) 0 cNat (.natLit 0)
  let wb := [mkWitnessCore defNm witTerm]
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := defNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat cNat,
    value? := some witTerm }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "EvilDef".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control F:** Impure OS/IO extern opcode (`0xF1`) in `MetaIr` (valid `outputAddr`) → REJECT (`0`)! -/
def negControlImpureMetaIr : Array Nat × Array Nat :=
  let srcStr := "def pureVal : Nat := 7"
  let srcBytes := srcStr.toUTF8
  let impureIr := listNatToByteArray [2, 0xF1, 0x0A]
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "pureVal".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bNat) [],
    value? := some (.natLit 7) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "ImpureIr".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 2 claimBytes srcBytes none none (some impureIr))

/-- **Negative Control G:** Retired `FLAG_FULL_COMPILER = 0x10` in `ElabClaimV2` header (valid `outputAddr`) → REJECT (`0`)! -/
def negControlRetiredFlag : Array Nat × Array Nat :=
  let srcBytes := "def ok : Nat := 1".toUTF8
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "ok".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bNat) [],
    value? := some (.natLit 1) }
  let rawHdr := listNatToByteArray [0xE8, 0x0B, 0x00, 0x07, 0x03, 1, 0x11] -- 0x10 retired bit set!
  let claimBytes := baAppend (baAppend rawHdr (AddressV1.b2m16Pure srcBytes).hash)
    (baAppend (computeEnvOutputAddrHost envWouldBe) (ByteArray.empty.push 0))
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control H (P0-1 Exploit):** Ill-typed `.app` arguments in `Eq.trans` (`0 = 1`) → REJECT (`0`)!
    `theorem one_eq_zero : 0 = 1 := by exact Eq.trans Nat 0 0 1 42 99` -/
def negControlOneEqZeroApp : Array Nat × Array Nat :=
  let srcStr := "theorem one_eq_zero : 0 = 1 := by exact Eq.trans Nat 0 0 1 42 99"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let badProof := mkEqTransExpr (.succ .zero) cNat (.natLit 0) (.natLit 0) (.natLit 1)
    (.natLit 42) (.natLit 99)
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "one_eq_zero".toUTF8), kind := .thm,
    isPrivate := false, levelParams := [],
    type := mkEqExpr (.succ .zero) cNat (.natLit 0) (.natLit 1),
    value? := some badProof }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "OneEqZero".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control I (P0-2 Exploit):** `theorem bogus : False := by ring` with `proofTerm := 999`
    AND **recomputed self-consistent `witnessDigest`, `bundleDigest`, `outputAddr`, and `claimBytes`** → REJECT (`0`)! -/
def negControlBogusFalseValidDigest : Array Nat × Array Nat :=
  let srcStr := "theorem bogus : False := by ring"
  let srcBytes := srcStr.toUTF8
  let thmNm := mkCSimple (byteArrayToListNat "bogus".toUTF8)
  let bogusProof : CExpr := .natLit 999
  let wb := [mkWitnessCore thmNm bogusProof] -- fully recomputed valid witnessDigest!
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := thmNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .const (mkCSimple bFalseCap) [],
    value? := some bogusProof }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "BogusFalse".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control J (P0-3 Exploit):** Unchecked `axiom myFalse : False` (valid `outputAddr`) → REJECT (`0`)! -/
def negControlUncheckedAxiom : Array Nat × Array Nat :=
  let srcStr := "axiom myFalse : False"
  let srcBytes := srcStr.toUTF8
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "myFalse".toUTF8), kind := .axio,
    isPrivate := false, levelParams := [],
    type := .const (mkCSimple bFalseCap) [], value? := none }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "AxiomFalse".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control K (P0-3 Exploit):** Shadowing prelude `True` via `def True : Prop := False` → REJECT (`0`)! -/
def negControlShadowPreludeTrue : Array Nat × Array Nat :=
  let srcStr := "def True : Prop := False"
  let srcBytes := srcStr.toUTF8
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple bTrueCap, kind := .defn false 1,
    isPrivate := false, levelParams := [],
    type := .sort .zero, value? := some (.const (mkCSimple bFalseCap) []) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "ShadowTrue".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control L (P0-3 Exploit):** Shadowing prelude `Eq` via `MetaIr` opcode `0x08` → REJECT (`0`)! -/
def negControlShadowPreludeEqMetaIr : Array Nat × Array Nat :=
  let srcStr := "def ok : Nat := 1"
  let srcBytes := srcStr.toUTF8
  let eTy : CExpr := .const (mkCSimple bNat) []
  let eVal : CExpr := .natLit 7
  let eqNm := mkCSimple bEq
  let irBytes : ByteArray :=
    let b := ByteArray.empty.push 2
    let b := baAppend (b.push 0x01 |>.push 0) ((encodeCExprWire? eTy).getD ByteArray.empty)
    let b := baAppend (b.push 0x01 |>.push 1) ((encodeCExprWire? eVal).getD ByteArray.empty)
    let b := baAppend (b.push 0x08 |>.push 0) (encodeCNameWire eqNm) |>.push 0 |>.push 1
    b.push 0x0A
  let env0 := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "ok".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := eTy, value? := some (.natLit 1) }
  let envWouldBe := cEnvAdd env0 {
    name := eqNm, kind := .defn false 1, isPrivate := false, levelParams := [],
    type := eTy, value? := some eVal }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "ShadowEq".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 2 claimBytes srcBytes none none (some irBytes))

/-- **Negative Control M (P0-4 Exploit):** Private value leak (`private def secret; abbrev pub := secret`) → REJECT (`0`)! -/
def negControlPrivateValueLeak : Array Nat × Array Nat :=
  let srcStr := "private def secret : Nat := 1\nabbrev pub : Nat := secret"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let secNm := mkCSimple (byteArrayToListNat "secret".toUTF8)
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := secNm, kind := .defn false 1, isPrivate := true, levelParams := [],
    type := cNat, value? := some (.natLit 1) }
  let envWouldBe := cEnvAdd env1 {
    name := mkCSimple (byteArrayToListNat "pub".toUTF8), kind := .defn true 1,
    isPrivate := false, levelParams := [],
    type := cNat, value? := some (.const secNm []) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "PrivLeak".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control N (P0-4 Exploit):** Mode 1 paired `ClaimV1.checkEnv` with forged `spec = 64×0x01, binding = 64×0x02` → REJECT (`0`)! -/
def negControlPairedForgedSpecBinding : Array Nat × Array Nat :=
  let srcStr :=
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let thmNm := mkCSimple (byteArrayToListNat "nat_self_eq".toUTF8)
  let wb := [mkWitnessCore thmNm proofTerm]
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let (envOut, _) := (elabDeclList { transparency := 2, respectTransparency := false }
    (some wb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let outAddr := computeEnvMerkleRootHost envOut
  let ec : ElabClaimV2Core := {
    kind := 2, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "Tier1Paired".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  let forgedSpec := ByteArray.mk (Array.replicate 64 (0x01 : UInt8))
  let forgedBind := ByteArray.mk (Array.replicate 64 (0x02 : UInt8))
  let targetBytes := encodePairedCheckEnv forgedSpec forgedBind outAddr
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 1 claimBytes srcBytes (some wb) (some targetBytes))

/-- **Negative Control O (P0-4 Exploit):** Unauthenticated `public import all SecretMod` + `importsAddr?`/`exportsAddr?` on `singleConst` (`kind = 3`) → REJECT (`0`)! -/
def negControlUnauthImportExportsAddr : Array Nat × Array Nat :=
  let srcStr := "public import all SecretMod\ndef x : Nat := 1"
  let srcBytes := srcStr.toUTF8
  let xEntry : CConstEntry := {
    name := mkCSimple (byteArrayToListNat "x".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [],
    type := .const (mkCSimple bNat) [], value? := some (.natLit 1) }
  let outAddr := (AddressV1.b2m16Pure ((encodeConstEntryCanon? xEntry).getD ByteArray.empty)).hash
  let ec : ElabClaimV2Core := {
    kind := 3, seedPrelude := true, -- singleConst forbids exportsAddr? AND importsAddr?
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := some (ByteArray.mk (Array.replicate 64 (0xAA : UInt8))),
    syntaxAddr? := none,
    exportsAddr? := some (ByteArray.mk (Array.replicate 64 (0xBB : UInt8))),
    proofWitness? := none,
    moduleName := byteArrayToListNat "UnauthImport".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control P (P1-3 Exploit):** Depth-257 witness term (`lam^257 1`) claiming `witnessDigest`
    of `lam^257 0` (previously collided at `0xFF` under fuel-256 truncation!) → REJECT (`0`)! -/
def negControlFuel256Truncation : Array Nat × Array Nat :=
  let srcStr := "theorem deep (n : Nat) : n = n := by ring"
  let srcBytes := srcStr.toUTF8
  let thmNm := mkCSimple (byteArrayToListNat "deep".toUTF8)
  let deep0 := mkDeepLamExpr 257 (.natLit 0)
  let deep1 := mkDeepLamExpr 257 (.natLit 1)
  let dig0 := (witnessTermDigestCore? thmNm [] deep0).getD zeroAddr64Core
  -- Submit `deep1` with `deep0`'s digest: fails closed because fuel-4096 `encodeCExprCanon?`
  -- NEVER truncates at depth 256 (ZERO `0xFF` collision)!
  let wbForged := [{ declName := thmNm, levelParams := [], proofTerm := deep1, witnessDigest := dig0 }]
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := thmNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 (.const (mkCSimple bNat) [])
      (mkEqExpr (.succ .zero) (.const (mkCSimple bNat) []) (.bvar 0) (.bvar 0)),
    value? := some deep1 }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wbForged),
    moduleName := byteArrayToListNat "Fuel256".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wbForged))

/-- **Negative Control Q (P1-3 Exploit):** Trojan-Source bidi override (`U+202E`) embedded in
    `MetaIr 0x08` declaration name → REJECT (`0`)! -/
def negControlBidiNameMetaIr : Array Nat × Array Nat :=
  let srcStr := "def ok : Nat := 1"
  let srcBytes := srcStr.toUTF8
  let eTy : CExpr := .const (mkCSimple bNat) []
  let eVal : CExpr := .natLit 7
  -- "evil" ++ U+202E (0xE2 0x80 0xAE) ++ "ok"
  let bidiNm := mkCSimple [101, 118, 105, 108, 0xE2, 0x80, 0xAE, 111, 107]
  let irBytes : ByteArray :=
    let b := ByteArray.empty.push 2
    let b := baAppend (b.push 0x01 |>.push 0) ((encodeCExprWire? eTy).getD ByteArray.empty)
    let b := baAppend (b.push 0x01 |>.push 1) ((encodeCExprWire? eVal).getD ByteArray.empty)
    let b := baAppend (b.push 0x08 |>.push 0) (encodeCNameWire bidiNm) |>.push 0 |>.push 1
    b.push 0x0A
  let env0 := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "ok".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := eTy, value? := some (.natLit 1) }
  let envWouldBe := cEnvAdd env0 {
    name := bidiNm, kind := .defn false 1, isPrivate := false, levelParams := [],
    type := eTy, value? := some eVal }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "BidiName".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 2 claimBytes srcBytes none none (some irBytes))

/-- **Negative Control R (Pollack Defense 1):** `set_option autoImplicit true` → REJECT (`0`)! -/
def negControlAutoImplicitOption : Array Nat × Array Nat :=
  let srcStr := "set_option autoImplicit true\ndef ok : Nat := 1"
  let srcBytes := srcStr.toUTF8
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "ok".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bNat) [],
    value? := some (.natLit 1) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "AutoImp".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control S (Pollack Defense 2):** Trojan-Source bidi override (`U+202E`) in source UTF-8 → REJECT (`0`)! -/
def negControlBidiSourceUtf8 : Array Nat × Array Nat :=
  let srcBytes := listNatToByteArray
    (byteArrayToListNat "def ok : Nat := 1 -- ".toUTF8 ++ [0xE2, 0x80, 0xAE])
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := mkCSimple (byteArrayToListNat "ok".toUTF8), kind := .defn false 1,
    isPrivate := false, levelParams := [], type := .const (mkCSimple bNat) [],
    value? := some (.natLit 1) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "BidiSrc".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control T (P1-4 Exploit):** Ill-sorted `inductive Bad : 0 where | mk : Nat` → REJECT (`0`)! -/
def negControlBadInductiveSort : Array Nat × Array Nat :=
  let srcStr := "inductive Bad : 0 where\n  | mk : Nat"
  let srcBytes := srcStr.toUTF8
  let badNm := mkCSimple (byteArrayToListNat "Bad".toUTF8)
  let mkNm := mkCStr2 (byteArrayToListNat "Bad".toUTF8) bMk
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := badNm, kind := .induct 0 [mkNm], isPrivate := false, levelParams := [],
    type := .sort (.succ .zero), value? := none }
  let envWouldBe := cEnvAdd env1 {
    name := mkNm, kind := .ctor badNm 0 0, isPrivate := false, levelParams := [],
    type := .const (mkCSimple bNat) [], value? := none }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "BadInd".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control U (P1-4 Exploit):** `macro_rules` smuggling in witnessed theorem body → REJECT (`0`)! -/
def negControlMacroRulesSmuggle : Array Nat × Array Nat :=
  let srcStr := "theorem sneakyMacro (n : Nat) : n = n := by macro_rules"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let thmNm := mkCSimple (byteArrayToListNat "sneakyMacro".toUTF8)
  let wb := [mkWitnessCore thmNm proofTerm]
  let envWouldBe := cEnvAdd (seedCircuitPrelude {}) {
    name := thmNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat (mkEqExpr (.succ .zero) cNat (.bvar 0) (.bvar 0)),
    value? := some proofTerm }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "MacroSmuggle".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control V (Re-audit P0-1 Exploit):** `Prop`-sorted structure with non-`Prop` field
    (`structure PNat : Prop where n : Nat`) + proof irrelevance proving `0 = 1` → REJECT (`0`)! -/
def negControlPropStructLargeElim : Array Nat × Array Nat :=
  let srcStr :=
    "structure PNat : Prop where\n" ++
    "  n : Nat\n" ++
    "theorem p0 : PNat := PNat.mk 0\n" ++
    "theorem zero_eq_one : 0 = 1 := by ring"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let pNatBytes := byteArrayToListNat "PNat".toUTF8
  let pNatNm := mkCSimple pNatBytes
  let pNatMk := mkCStr2 pNatBytes bMk
  let pNatN := mkCStr2 pNatBytes [110]
  let p0Nm := mkCSimple (byteArrayToListNat "p0".toUTF8)
  let zEq1Nm := mkCSimple (byteArrayToListNat "zero_eq_one".toUTF8)
  let cPNat := CExpr.const pNatNm []
  let mk0 := CExpr.app (.const pNatMk []) (.natLit 0)
  let mk1 := CExpr.app (.const pNatMk []) (.natLit 1)
  let cP0 := CExpr.const p0Nm []
  let eqP0 := mkEqTransExpr .zero cPNat mk0 cP0 mk1
    (mkEqReflExpr .zero cPNat mk0) (mkEqReflExpr .zero cPNat cP0)
  let proofZeroEqOne := mkCongrArgExpr .zero (.succ .zero) cPNat cNat mk0 mk1 (.const pNatN []) eqP0
  let wb := [mkWitnessCore zEq1Nm proofZeroEqOne]
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := pNatNm, kind := .induct 0 [pNatMk], isPrivate := false, levelParams := [],
    type := .sort .zero, value? := none }
  let env2 := cEnvAdd env1 {
    name := pNatMk, kind := .ctor pNatNm 0 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [110]) 0 cNat cPNat, value? := none }
  let env3 := cEnvAdd env2 {
    name := pNatN, kind := .defn true 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [115]) 0 cPNat cNat,
    value? := some (.lam (mkCSimple [115]) 0 cPNat (.proj pNatNm 0 (.bvar 0))) }
  let env4 := cEnvAdd env3 {
    name := p0Nm, kind := .thm, isPrivate := false, levelParams := [],
    type := cPNat, value? := some mk0 }
  let envWouldBe := cEnvAdd env4 {
    name := zEq1Nm, kind := .thm, isPrivate := false, levelParams := [],
    type := mkEqExpr (.succ .zero) cNat (.natLit 0) (.natLit 1),
    value? := some proofZeroEqOne }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestHost wb),
    moduleName := byteArrayToListNat "PropStructElim".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control W (Re-audit P0-2 Exploit):** `seedPrelude = false`, user declares empty
    `inductive Nat : Prop where` and inhabits it with `.natLit 0` (`theorem absurd : Nat := 0`) → REJECT (`0`)! -/
def negControlEmptyNatPropNoPrelude : Array Nat × Array Nat :=
  let srcStr := "inductive Nat : Prop where\ntheorem absurd : Nat := 0"
  let srcBytes := srcStr.toUTF8
  let natNm := mkCSimple bNat
  let absurdNm := mkCSimple (byteArrayToListNat "absurd".toUTF8)
  let env1 := cEnvAdd {} {
    name := natNm, kind := .induct 0 [], isPrivate := false, levelParams := [],
    type := .sort .zero, value? := none }
  let envWouldBe := cEnvAdd env1 {
    name := absurdNm, kind := .thm, isPrivate := false, levelParams := [],
    type := .const natNm [], value? := some (.natLit 0) }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := false,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "EmptyNatProp".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control X (Re-audit P1-4 Exploit):** Impredicative `Type 0` inductive
    (`inductive Bad : Type where | mk : Type -> Bad`) → REJECT (`0`)! -/
def negControlImpredicativeTypeInductive : Array Nat × Array Nat :=
  let srcStr := "inductive Bad : Type where\n  | mk : Type -> Bad"
  let srcBytes := srcStr.toUTF8
  let badNm := mkCSimple (byteArrayToListNat "Bad".toUTF8)
  let mkNm := mkCStr2 (byteArrayToListNat "Bad".toUTF8) bMk
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := badNm, kind := .induct 0 [mkNm], isPrivate := false, levelParams := [],
    type := .sort (.succ .zero), value? := none }
  let envWouldBe := cEnvAdd env1 {
    name := mkNm, kind := .ctor badNm 0 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [95]) 0 (.sort (.succ .zero)) (.const badNm []),
    value? := none }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "ImpredInd".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control Y (v3 Re-audit P0-1 Exploit):** Negative-recursive `Prop` structure
    (`structure Bad : Prop where h : Bad -> 0 = 1`) proving `0 = 1` with `seedPrelude = true`,
    Mode 0, zero witness → REJECT (`0`)! -/
def negControlNegRecPropStruct : Array Nat × Array Nat :=
  let srcStr := "structure Bad : Prop where\n  h : Bad -> 0 = 1\ntheorem zero_eq_one : 0 = 1 := (fun (b : Bad) => b.h b) (Bad.mk (fun (b : Bad) => b.h b))"
  let srcBytes := srcStr.toUTF8
  let badB := byteArrayToListNat "Bad".toUTF8
  let badNm := mkCSimple badB
  let mkNm := mkCStr2 badB bMk
  let hNm := mkCStr2 badB [104]
  let z1Nm := mkCSimple (byteArrayToListNat "zero_eq_one".toUTF8)
  let eq01 := mkEqExpr (.succ .zero) (.const (mkCSimple bNat) []) (.natLit 0) (.natLit 1)
  let badToEq := CExpr.forallE (mkCSimple [95]) 0 (.const badNm []) eq01
  let selfApp := CExpr.lam (mkCSimple [98]) 0 (.const badNm []) (.app (.proj badNm 0 (.bvar 0)) (.bvar 0))
  let badPf := CExpr.app selfApp (.app (.const mkNm []) selfApp)
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := badNm, kind := .induct 0 [mkNm], isPrivate := false, levelParams := [],
    type := .sort .zero, value? := none }
  let env2 := cEnvAdd env1 {
    name := mkNm, kind := .ctor badNm 0 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [104]) 0 badToEq (.const badNm []), value? := none }
  let env3 := cEnvAdd env2 {
    name := hNm, kind := .defn true 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [115]) 0 (.const badNm []) badToEq,
    value? := some (.lam (mkCSimple [115]) 0 (.const badNm []) (.proj badNm 0 (.bvar 0))) }
  let envWouldBe := cEnvAdd env3 {
    name := z1Nm, kind := .thm, isPrivate := false, levelParams := [],
    type := eq01, value? := some badPf }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "NegRecPropStruct".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- **Negative Control Z (v3 Re-audit P0-1 Exploit):** Negative-recursive `Type` structure
    (`structure Bad : Type where h : Bad -> 0 = 1`) proving `0 = 1` with `seedPrelude = true`,
    Mode 0, zero witness → REJECT (`0`)! -/
def negControlNegRecTypeStruct : Array Nat × Array Nat :=
  let srcStr := "structure Bad : Type where\n  h : Bad -> 0 = 1\ntheorem zero_eq_one : 0 = 1 := (fun (b : Bad) => b.h b) (Bad.mk (fun (b : Bad) => b.h b))"
  let srcBytes := srcStr.toUTF8
  let badB := byteArrayToListNat "Bad".toUTF8
  let badNm := mkCSimple badB
  let mkNm := mkCStr2 badB bMk
  let hNm := mkCStr2 badB [104]
  let z1Nm := mkCSimple (byteArrayToListNat "zero_eq_one".toUTF8)
  let eq01 := mkEqExpr (.succ .zero) (.const (mkCSimple bNat) []) (.natLit 0) (.natLit 1)
  let badToEq := CExpr.forallE (mkCSimple [95]) 0 (.const badNm []) eq01
  let selfApp := CExpr.lam (mkCSimple [98]) 0 (.const badNm []) (.app (.proj badNm 0 (.bvar 0)) (.bvar 0))
  let badPf := CExpr.app selfApp (.app (.const mkNm []) selfApp)
  let env1 := cEnvAdd (seedCircuitPrelude {}) {
    name := badNm, kind := .induct 0 [mkNm], isPrivate := false, levelParams := [],
    type := .sort (.succ .zero), value? := none }
  let env2 := cEnvAdd env1 {
    name := mkNm, kind := .ctor badNm 0 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [104]) 0 badToEq (.const badNm []), value? := none }
  let env3 := cEnvAdd env2 {
    name := hNm, kind := .defn true 1, isPrivate := false, levelParams := [],
    type := .forallE (mkCSimple [115]) 0 (.const badNm []) badToEq,
    value? := some (.lam (mkCSimple [115]) 0 (.const badNm []) (.proj badNm 0 (.bvar 0))) }
  let envWouldBe := cEnvAdd env3 {
    name := z1Nm, kind := .thm, isPrivate := false, levelParams := [],
    type := eq01, value? := some badPf }
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddrHost envWouldBe,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "NegRecTypeStruct".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- Complete executable suite (3 positive + 26 negative controls = 29 fixtures) for host & Rust STARK export. -/
def allCircuitFixtures : List (String × Nat × Array Nat × Array Nat) := [
  ("case1_tier1_prop_def",             1, testCase1Fixture.1,                  testCase1Fixture.2),
  ("case1b_paired_checkenv",           1, testCase1PairedFixture.1,            testCase1PairedFixture.2),
  ("case2_meta_v2_simp_metair",        1, testCase2Fixture.1,                  testCase2Fixture.2),
  ("negA_wrong_output_digest",         0, negControlWrongOutputDigest.1,       negControlWrongOutputDigest.2),
  ("negB_tampered_witness",            0, negControlTamperedWitness.1,         negControlTamperedWitness.2),
  ("negC_sorryAx_injection",           0, negControlSorryAxInjection.1,        negControlSorryAxInjection.2),
  ("negD_by_sorry_smuggle",            0, negControlBySorrySmuggle.1,          negControlBySorrySmuggle.2),
  ("negE_witness_on_def",              0, negControlWitnessOnDef.1,            negControlWitnessOnDef.2),
  ("negF_impure_metair_extern",        0, negControlImpureMetaIr.1,            negControlImpureMetaIr.2),
  ("negG_retired_flag_0x10",           0, negControlRetiredFlag.1,             negControlRetiredFlag.2),
  ("negH_one_eq_zero_app_illtyped",    0, negControlOneEqZeroApp.1,            negControlOneEqZeroApp.2),
  ("negI_bogus_false_999_valid_digest",0, negControlBogusFalseValidDigest.1,   negControlBogusFalseValidDigest.2),
  ("negJ_unchecked_axiom_myFalse",     0, negControlUncheckedAxiom.1,          negControlUncheckedAxiom.2),
  ("negK_shadow_prelude_True",         0, negControlShadowPreludeTrue.1,       negControlShadowPreludeTrue.2),
  ("negL_shadow_prelude_Eq_metair",    0, negControlShadowPreludeEqMetaIr.1,   negControlShadowPreludeEqMetaIr.2),
  ("negM_private_value_leak",          0, negControlPrivateValueLeak.1,        negControlPrivateValueLeak.2),
  ("negN_paired_forged_spec_binding",  0, negControlPairedForgedSpecBinding.1, negControlPairedForgedSpecBinding.2),
  ("negO_unauth_import_and_exportsAddr",0, negControlUnauthImportExportsAddr.1, negControlUnauthImportExportsAddr.2),
  ("negP_fuel256_depth257_truncation", 0, negControlFuel256Truncation.1,       negControlFuel256Truncation.2),
  ("negQ_bidi_name_metair",            0, negControlBidiNameMetaIr.1,          negControlBidiNameMetaIr.2),
  ("negR_autoImplicit_option",         0, negControlAutoImplicitOption.1,      negControlAutoImplicitOption.2),
  ("negS_bidi_source_utf8",            0, negControlBidiSourceUtf8.1,          negControlBidiSourceUtf8.2),
  ("negT_bad_inductive_sort",          0, negControlBadInductiveSort.1,        negControlBadInductiveSort.2),
  ("negU_macro_rules_smuggle",         0, negControlMacroRulesSmuggle.1,       negControlMacroRulesSmuggle.2),
  ("negV_prop_struct_large_elim",      0, negControlPropStructLargeElim.1,     negControlPropStructLargeElim.2),
  ("negW_empty_nat_prop_no_prelude",   0, negControlEmptyNatPropNoPrelude.1,   negControlEmptyNatPropNoPrelude.2),
  ("negX_impredicative_type_inductive",0, negControlImpredicativeTypeInductive.1, negControlImpredicativeTypeInductive.2),
  ("negY_neg_rec_prop_struct",         0, negControlNegRecPropStruct.1,        negControlNegRecPropStruct.2),
  ("negZ_neg_rec_type_struct",         0, negControlNegRecTypeStruct.1,        negControlNegRecTypeStruct.2)
]

end Ix.Frontend.Elab.CircuitEntryV2

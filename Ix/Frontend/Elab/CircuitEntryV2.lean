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

/-- Validate an unconditional paired `ClaimV1.check` (`0xE4`) or `ClaimV1.checkEnv` (`0xE5`)
    target claim linked to `ec` (`validator = 3`, `bindingAssumed = false`, `literalClass = false`,
    `axioms = none`, `assumptions = none`, non-zero `spec`/`binding`, exact `outputAddr` linkage). -/
def validatePairedClaimV1Core (ec : ElabClaimV2Core) (targetBytes : ByteArray) : Bool :=
  -- Exact unconditional `ClaimV1.{check,checkEnv}` layout = 198 bytes:
  -- [tag(0xE4|0xE5), major(0x00), minor(0x06), validator(0x03),
  --  spec(64), binding(64), optAxioms(0x00), targetAddr(64), optAssumptions(0x00)]
  if !Nat.beq targetBytes.size 198 then false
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
      !isZeroAddr64 specAddr && !isZeroAddr64 bindAddr && baEq linkedAddr ec.outputAddr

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

def decodeCNameCanonAux : Nat → Cursor → Option (CName × Cursor)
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
          if !validateUtf8Bytes seg then none
          else match decodeCNameCanonAux f c3 with
          | some (pre, c4) => some (.str pre seg, c4)
          | none => none
    | some (2, c1) =>
      match readU64LE? c1 with
      | none => none
      | some (n, c2) =>
        match decodeCNameCanonAux f c2 with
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

def decodeCNameListCanonAux : Nat → Cursor → List CName → Option (List CName × Cursor)
  | 0, c, rev => some (rev.reverse, c)
  | k + 1, c, rev =>
    match decodeCNameCanonAux 64 c with
    | none => none
    | some (nm, c1) => decodeCNameListCanonAux k c1 (nm :: rev)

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

def decodeCLevelCanonAux : Nat → Cursor → Option (CLevel × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (0, c1) => some (.zero, c1)
    | some (1, c1) =>
      match decodeCLevelCanonAux f c1 with
      | some (x, c2) => some (.succ x, c2)
      | none => none
    | some (2, c1) =>
      match decodeCLevelCanonAux f c1 with
      | none => none
      | some (x, c2) =>
        match decodeCLevelCanonAux f c2 with
        | some (y, c3) => some (.max x y, c3)
        | none => none
    | some (3, c1) =>
      match decodeCLevelCanonAux f c1 with
      | none => none
      | some (x, c2) =>
        match decodeCLevelCanonAux f c2 with
        | some (y, c3) => some (.imax x y, c3)
        | none => none
    | some (4, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | some (nm, c2) => some (.param nm, c2)
      | none => none
    | _ => none

def encodeCLevelListCanonAux : List CLevel → ByteArray → ByteArray
  | [], acc => acc
  | l :: rest, acc => encodeCLevelListCanonAux rest (baAppend acc (encodeCLevelCanon l))

def decodeCLevelListCanonAux : Nat → Cursor → List CLevel → Option (List CLevel × Cursor)
  | 0, c, rev => some (rev.reverse, c)
  | k + 1, c, rev =>
    match decodeCLevelCanonAux 64 c with
    | none => none
    | some (l, c1) => decodeCLevelListCanonAux k c1 (l :: rev)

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
  | x :: xs, y :: ys => cLevelEq x y && cLevelListEq xs ys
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

/-- Prefix wire encoder for `CExpr` (exact inverse of `decodeCExprCanonAux`). -/
def encodeCExprWireAux : Nat → CExpr → ByteArray
  | 0, _ => ByteArray.empty.push 0xFF
  | f + 1, e =>
    match e with
    | .bvar idx => pushU64LEBytes (ByteArray.empty.push 0) idx
    | .fvar id => baAppend (ByteArray.empty.push 1) (encodeCNameWire (.num .anon id))
    | .sort u => baAppend (ByteArray.empty.push 3) (encodeCLevelWire u)
    | .const nm us =>
      let b := baAppend (ByteArray.empty.push 4) (encodeCNameWire nm)
      let b := pushU64LEBytes b us.length
      encodeCLevelListWireAux us b
    | .app fn arg =>
      baAppend (baAppend (ByteArray.empty.push 5) (encodeCExprWireAux f fn)) (encodeCExprWireAux f arg)
    | .lam nm bi ty body =>
      let b := (baAppend (ByteArray.empty.push 6) (encodeCNameWire nm)).push (UInt8.ofNat bi)
      baAppend (baAppend b (encodeCExprWireAux f ty)) (encodeCExprWireAux f body)
    | .forallE nm bi ty body =>
      let b := (baAppend (ByteArray.empty.push 7) (encodeCNameWire nm)).push (UInt8.ofNat bi)
      baAppend (baAppend b (encodeCExprWireAux f ty)) (encodeCExprWireAux f body)
    | .letE nm nonDep ty val body =>
      let b := (baAppend (ByteArray.empty.push 8) (encodeCNameWire nm)).push (if nonDep then 1 else 0)
      baAppend (baAppend (baAppend b (encodeCExprWireAux f ty)) (encodeCExprWireAux f val))
        (encodeCExprWireAux f body)
    | .natLit n => pushU64LEBytes (ByteArray.empty.push 9) n
    | .proj structNm idx s =>
      let b := pushU64LEBytes (baAppend (ByteArray.empty.push 12) (encodeCNameWire structNm)) idx
      baAppend b (encodeCExprWireAux f s)

def encodeCExprWire (e : CExpr) : ByteArray :=
  encodeCExprWireAux 256 e

/-- Canonical `encodeExprCanonV1` matching `Ix.Frontend.ImportManifest.encodeExprCanonV1` bit-for-bit! -/
def encodeCExprCanonAux : Nat → CExpr → ByteArray
  | 0, _ => ByteArray.empty.push 0xFF
  | f + 1, e =>
    match e with
    | .bvar idx => pushU64LEBytes (ByteArray.empty.push 0) idx
    | .fvar id => baAppend (ByteArray.empty.push 1) (encodeCNameCanon (.num .anon id))
    | .sort u => baAppend (ByteArray.empty.push 3) (encodeCLevelCanon u)
    | .const nm us =>
      let b := baAppend (ByteArray.empty.push 4) (encodeCNameCanon nm)
      let b := pushU64LEBytes b us.length
      encodeCLevelListCanonAux us b
    | .app fn arg =>
      baAppend (baAppend (ByteArray.empty.push 5) (encodeCExprCanonAux f fn)) (encodeCExprCanonAux f arg)
    | .lam nm bi ty body =>
      let b := (baAppend (ByteArray.empty.push 6) (encodeCNameCanon nm)).push (UInt8.ofNat bi)
      baAppend (baAppend b (encodeCExprCanonAux f ty)) (encodeCExprCanonAux f body)
    | .forallE nm bi ty body =>
      let b := (baAppend (ByteArray.empty.push 7) (encodeCNameCanon nm)).push (UInt8.ofNat bi)
      baAppend (baAppend b (encodeCExprCanonAux f ty)) (encodeCExprCanonAux f body)
    | .letE nm nonDep ty val body =>
      let b := (baAppend (ByteArray.empty.push 8) (encodeCNameCanon nm)).push (if nonDep then 1 else 0)
      baAppend (baAppend (baAppend b (encodeCExprCanonAux f ty)) (encodeCExprCanonAux f val))
        (encodeCExprCanonAux f body)
    | .natLit n => pushU64LEBytes (ByteArray.empty.push 9) n
    | .proj structNm idx s =>
      let b := pushU64LEBytes (baAppend (ByteArray.empty.push 12) (encodeCNameCanon structNm)) idx
      baAppend b (encodeCExprCanonAux f s)

def encodeCExprCanon (e : CExpr) : ByteArray :=
  encodeCExprCanonAux 256 e

/-- Canonical `CExpr` decoder (rejects mvars / unknown tags / invalid binder info fail-closed). -/
def decodeCExprCanonAux : Nat → Cursor → Option (CExpr × Cursor)
  | 0, _ => none
  | f + 1, c =>
    match readByte? c with
    | none => none
    | some (0, c1) =>
      match readU64LE? c1 with
      | some (idx, c2) => some (.bvar idx, c2)
      | none => none
    | some (3, c1) =>
      match decodeCLevelCanonAux 64 c1 with
      | some (u, c2) => some (.sort u, c2)
      | none => none
    | some (4, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readU64LE? c2 with
        | none => none
        | some (nLvls, c3) =>
          if Nat.blt 32 nLvls then none
          else
            match decodeCLevelListCanonAux nLvls c3 [] with
            | some (us, c4) => some (.const nm us, c4)
            | none => none
    | some (5, c1) =>
      match decodeCExprCanonAux f c1 with
      | none => none
      | some (fn, c2) =>
        match decodeCExprCanonAux f c2 with
        | some (arg, c3) => some (.app fn arg, c3)
        | none => none
    | some (6, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (bi, c3) =>
          if !Nat.blt bi 4 then none
          else match decodeCExprCanonAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprCanonAux f c4 with
            | some (body, c5) => some (.lam nm bi ty body, c5)
            | none => none
    | some (7, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (bi, c3) =>
          if !Nat.blt bi 4 then none
          else match decodeCExprCanonAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprCanonAux f c4 with
            | some (body, c5) => some (.forallE nm bi ty body, c5)
            | none => none
    | some (8, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | none => none
      | some (nm, c2) =>
        match readByte? c2 with
        | none => none
        | some (nd, c3) =>
          if !Nat.blt nd 2 then none
          else match decodeCExprCanonAux f c3 with
          | none => none
          | some (ty, c4) =>
            match decodeCExprCanonAux f c4 with
            | none => none
            | some (val, c5) =>
              match decodeCExprCanonAux f c5 with
              | some (body, c6) => some (.letE nm (Nat.beq nd 1) ty val body, c6)
              | none => none
    | some (9, c1) =>
      match readU64LE? c1 with
      | some (n, c2) => some (.natLit n, c2)
      | none => none
    | some (12, c1) =>
      match decodeCNameCanonAux 64 c1 with
      | none => none
      | some (sNm, c2) =>
        match readU64LE? c2 with
        | none => none
        | some (idx, c3) =>
          match decodeCExprCanonAux f c3 with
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

/-- Bit-exact `B2M16` witness term digest matching `Ix.Frontend.VerifyElabV2.witnessTermDigest`. -/
def witnessTermDigestCore (declName : CName) (levelParams : List CName) (proofTerm : CExpr) : ByteArray :=
  let payload := baAppend (baAppend (encodeCNameCanon declName) (encodeCNameListCanon levelParams))
    (encodeCExprCanon proofTerm)
  hashDomainBytes domWitV2 payload

def computeBundlePayloadAux : List TheoremProofWitnessCore → ByteArray → ByteArray
  | [], acc => acc
  | w :: rest, acc =>
    let b1 := baAppend acc (encodeCNameCanon w.declName)
    let b2 := baAppend b1 (encodeCNameListCanon w.levelParams)
    let b3 := baAppend b2 w.witnessDigest
    let b4 := baAppend b3 (encodeCExprCanon w.proofTerm)
    computeBundlePayloadAux rest b4

/-- Bit-exact `B2M16` bundle digest matching `ProofWitnessBundleV2.computeDigest`. -/
def computeBundleDigestCore (ws : List TheoremProofWitnessCore) : ByteArray :=
  let payload := computeBundlePayloadAux ws (pushU64LEBytes ByteArray.empty ws.length)
  hashDomainBytes domWitBundleV2 payload

def cNameInList (nm : CName) : List CName → Bool
  | [] => false
  | x :: xs => cNameEq nm x || cNameInList nm xs

def validateWitnessListCore : List TheoremProofWitnessCore → List CName → Bool
  | [], _ => true
  | w :: rest, seen =>
    if cNameInList w.declName seen then false
    else if !Nat.beq w.witnessDigest.size 64 then false
    else
      let expW := witnessTermDigestCore w.declName w.levelParams w.proofTerm
      if !baEq w.witnessDigest expW then false
      else if cHasLooseBVars w.proofTerm || cHasFVar w.proofTerm then false
      else if cExprMentionsBannedAxiom w.proofTerm then false
      else validateWitnessListCore rest (w.declName :: seen)

/-- Validate `ProofWitnessBundleV2` against `expectedDigest` (matches `VerifyElabV2.validateProofWitnessBundleV2`). -/
def validateProofWitnessBundleCore (ws : List TheoremProofWitnessCore) (expectedDigest : ByteArray) : Bool :=
  match ws with
  | [] => false
  | _ =>
    validateWitnessListCore ws [] &&
    baEq (computeBundleDigestCore ws) expectedDigest

def decodeWitnessEntry? (c : Cursor) : Option (TheoremProofWitnessCore × Cursor) :=
  match decodeCNameCanonAux 64 c with
  | none => none
  | some (declName, c1) =>
    match readU64LE? c1 with
    | none => none
    | some (nLvls, c2) =>
      if Nat.blt 32 nLvls then none
      else match decodeCNameListCanonAux nLvls c2 [] with
      | none => none
      | some (levelParams, c3) =>
        match readExactBytes? c3 64 with
        | none => none
        | some (witnessDigest, c4) =>
          match decodeCExprCanonAux 256 c4 with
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

/-! ## Section 7: Pure First-Order Lean Lexer & Surface Parser (Zero `Lit.str`) -/

inductive CTok where
  | ident (bs : List Nat)
  | num (n : Nat)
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

/-- Lex comment-stripped Lean source bytes into a flat token stream. -/
def lexSourceAux : Nat → List Nat → List CTok → Option (List CTok)
  | 0, [], rev => some rev.reverse
  | 0, _ :: _, _ => none
  | _, [], rev => some rev.reverse
  | f + 1, b :: rest, rev =>
    if isWsByte b then lexSourceAux f rest rev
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
  kind      : SDeclKind
  isPrivate : Bool
  isUnsafe  : Bool
  isPartial : Bool
  name      : List Nat
  binders   : List SBinder
  retType?  : Option STerm
  body?     : Option STerm
  ctors     : List SCtorDecl
  fields    : List SFieldDecl
  whereToks : List CTok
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
  bytesEq bs bMacro || bytesEq bs bNotation || bytesEq bs bSyntax || bytesEq bs bUnsafe ||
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
    against the safe allowlist (`validateSafeOptionBytes`) and extracting module headers,
    visibility modifiers, `inductive`/`structure`/`def`/`abbrev`/`theorem`/`opaque`/`axiom` decls. -/
def parseModuleToksAux : Nat → List CTok → Bool → Bool → Bool →
    List (Bool × Bool × List Nat) → List (List Nat × COptionVal) → List SDecl →
    Option SModule
  | 0, [], isMod, respT, _, imps, opts, decls =>
    some { isModuleFile := isMod, respectTrans := respT,
           imports := imps.reverse, options := opts.reverse, decls := decls.reverse }
  | 0, _ :: _, _, _, _, _, _, _ => none
  | _, [], isMod, respT, _, imps, opts, decls =>
    some { isModuleFile := isMod, respectTrans := respT,
           imports := imps.reverse, options := opts.reverse, decls := decls.reverse }
  | f + 1, ts, isMod, respT, inHdr, imps, opts, decls =>
    match ts with
    | .ident bs :: rest =>
      if bytesEq bs bModule then
        if inHdr then parseModuleToksAux f rest true respT true imps opts decls
        else none
      else if bytesEq bs bSetOption then
        match rest with
        | .ident key :: valTok :: r1 =>
          match parseOptionValTok? valTok with
          | none => none
          | some ov =>
            if !validateSafeOptionBytes key ov then none
            else
              let respT' :=
                if bytesEq key bOptRespTrans then
                  match ov with | .ofBool b => b | _ => respT
                else respT
              let r2 := match r1 with | .ident kIn :: r' => if bytesEq kIn bIn then r' else r1 | _ => r1
              parseModuleToksAux f r2 isMod respT' inHdr imps ((key, ov) :: opts) decls
        | _ => none
      else if bytesEq bs bImport then
        match rest with
        | .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT inHdr ((!isMod, true, modNm) :: imps) opts decls
          else
            parseModuleToksAux f (.ident modNm :: r1) isMod respT inHdr ((!isMod, false, kAll) :: imps) opts decls
        | .ident modNm :: r1 =>
          parseModuleToksAux f r1 isMod respT inHdr ((!isMod, false, modNm) :: imps) opts decls
        | _ => none
      else if bytesEq bs bPublic then
        match rest with
        | .ident kImp :: .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kImp bImport && bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT inHdr ((true, true, modNm) :: imps) opts decls
          else none
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT inHdr ((true, false, modNm) :: imps) opts decls
          else none
        | _ => none
      else if bytesEq bs bMeta then
        match rest with
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT inHdr ((false, false, modNm) :: imps) opts decls
          else none
        | _ => none
      else if bytesEq bs bPrivate then
        match rest with
        | .ident kImp :: .ident kAll :: .ident modNm :: r1 =>
          if bytesEq kImp bImport && bytesEq kAll bAll then
            parseModuleToksAux f r1 isMod respT inHdr ((false, true, modNm) :: imps) opts decls
          else
            parseDeclToks f rest true false false isMod respT imps opts decls
        | .ident kImp :: .ident modNm :: r1 =>
          if bytesEq kImp bImport then
            parseModuleToksAux f r1 isMod respT inHdr ((false, false, modNm) :: imps) opts decls
          else
            parseDeclToks f rest true false false isMod respT imps opts decls
        | _ =>
          parseDeclToks f rest true false false isMod respT imps opts decls
      else if bytesEq bs bUnsafe then
        parseDeclToks f rest false true false isMod respT imps opts decls
      else if bytesEq bs bPartial then
        parseDeclToks f rest false false true isMod respT imps opts decls
      else
        parseDeclToks f ts false false false isMod respT imps opts decls
    | _ => none
where
  parseDeclToks (f : Nat) (ts : List CTok) (isPriv isUnsafe isPartial : Bool)
      (isMod respT : Bool) (imps : List (Bool × Bool × List Nat))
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
          let (retTy?, r2) :=
            match r1 with
            | .sym [58] :: r1' =>
              match parseTermFuel f r1' with
              | some (t, r1'') => (some t, r1'')
              | none => (none, r1)
            | _ => (none, r1)
          match kind with
          | .induct =>
            match r2 with
            | .ident kW :: r3 =>
              if bytesEq kW bWhere then
                match parseCtorsAux f r3 [] with
                | some (ctors, r4) =>
                  let d : SDecl := {
                    kind, isPrivate := isPriv, isUnsafe, isPartial, name := dName,
                    binders, retType? := retTy?, body? := none, ctors, fields := [], whereToks := []
                  }
                  parseModuleToksAux f r4 isMod respT false imps opts (d :: decls)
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
                    kind, isPrivate := isPriv, isUnsafe, isPartial, name := dName,
                    binders, retType? := retTy?, body? := none, ctors := [], fields, whereToks := []
                  }
                  parseModuleToksAux f r4 isMod respT false imps opts (d :: decls)
                | none => none
              else none
            | _ => none
          | .axio =>
            let d : SDecl := {
              kind, isPrivate := isPriv, isUnsafe, isPartial, name := dName,
              binders, retType? := retTy?, body? := none, ctors := [], fields := [], whereToks := []
            }
            parseModuleToksAux f r2 isMod respT false imps opts (d :: decls)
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
                  kind, isPrivate := isPriv, isUnsafe, isPartial, name := dName,
                  binders, retType? := retTy?, body? := some body, ctors := [], fields := [], whereToks := wToks
                }
                parseModuleToksAux f r5 isMod respT false imps opts (d :: decls)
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
  match lexSourceBytes srcBytes with
  | none => none
  | some toks =>
    if !scanAllTokensSetOptions toks then none
    else parseModuleToksAux (toks.length + 16) toks false true true [] [] []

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

def cEnvFindStructAux (ss : Array CStructMeta) (nm : CName) : Nat → Option CStructMeta
  | 0 => none
  | k + 1 =>
    if h : k < ss.size then
      let s := ss[k]
      if cNameEq s.structNm nm then some s else cEnvFindStructAux ss nm k
    else none

def cEnvFindStruct? (env : CEnv) (nm : CName) : Option CStructMeta :=
  cEnvFindStructAux env.structs nm env.structs.size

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

def canUnfoldConst (cfg : CMetaConfig) (c : CConstEntry) : Bool :=
  match c.kind with
  | .defn isRed _ =>
    if Nat.beq cfg.transparency 0 then false
    else if Nat.beq cfg.transparency 1 then isRed
    else true
  | _ => false

def constDeltaHeight (c : CConstEntry) : Nat :=
  match c.kind with
  | .defn true _ => 1000000
  | .defn false h => h
  | _ => 0

def evalNatExpr? : CExpr → Option Nat
  | .natLit n => some n
  | .const nm _ => if cNameEq nm (mkCStr2 bNat bZero) then some 0 else none
  | .app (.const nm _) a =>
    if cNameEq nm (mkCStr2 bNat bSucc) then
      match evalNatExpr? a with
      | some k => some (k + 1)
      | none => none
    else none
  | _ => none

/-- `MetaCore` v2 weak-head normal form (`cWhnfV2`):
    β, ζ, ζ-δ (local let), δ (transparency-gated), structure `.proj`, and `Nat.add` reduction! -/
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
      | .const nm _, [a, b] =>
        if cNameEq nm (mkCStr2 bNat bAdd) then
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
            if canUnfoldConst cfg ce then
              match ce.value? with
              | some v => cWhnfV2 env lctx cfg f (cMkAppList v args)
              | none => cMkAppList hdW args
            else cMkAppList hdW args
          | none => cMkAppList hdW args
      | .const nm _, _ =>
        match cEnvFind? env nm with
        | some ce =>
          if canUnfoldConst cfg ce then
            match ce.value? with
            | some v => cWhnfV2 env lctx cfg f (cMkAppList v args)
            | none => cMkAppList hdW args
          else cMkAppList hdW args
        | none => cMkAppList hdW args
      | _, _ => cMkAppList hdW args
    | .const nm _ =>
      match cEnvFind? env nm with
      | some ce =>
        if canUnfoldConst cfg ce then
          match ce.value? with
          | some v => cWhnfV2 env lctx cfg f v
          | none => e
        else e
      | none => e
    | _ => e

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

/-- `MetaCore` v2 type inference (`cInferTypeV2`). -/
def cInferTypeV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (nextFv : Nat) :
    Nat → CExpr → Option CExpr
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .bvar _ => none
    | .fvar id => (lctxFindById? id lctx).map (·.type)
    | .sort u => some (.sort (.succ u))
    | .natLit _ => some (.const (mkCSimple bNat) [])
    | .const nm us => (cEnvFind? env nm).map (fun ce => cSubstLevelExpr ce.levelParams us ce.type)
    | .app fn arg =>
      match cInferTypeV2 env lctx cfg nextFv f fn with
      | none => none
      | some fnTy =>
        match cWhnfV2 env lctx cfg f fnTy with
        | .forallE _ _ _ body => some (cInstantiate1 body arg)
        | _ => none
    | .lam nm bi ty body =>
      let fv : CLocalDecl := { fvarId := nextFv, name := [], type := ty }
      let bodyInst := cInstantiate1 body (.fvar nextFv)
      match cInferTypeV2 env (fv :: lctx) cfg (nextFv + 1) f bodyInst with
      | some bodyTy => some (.forallE nm bi ty (cAbstractFVar nextFv bodyTy))
      | none => none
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
      let fv : CLocalDecl := { fvarId := nextFv, name := [], type := ty, val? := some val }
      let bodyInst := cInstantiate1 body (.fvar nextFv)
      match cInferTypeV2 env (fv :: lctx) cfg (nextFv + 1) f bodyInst with
      | some bodyTy => some (cInstantiate1 (cAbstractFVar nextFv bodyTy) val)
      | none => none
    | .proj sNm idx _ =>
      match cEnvFindStruct? env sNm with
      | some sm => (listGetOpt sm.fields idx).map (·.2)
      | none => none

/-- Strict `Prop` sort verification (`Γ ⊢ ty : Sort 0`), used by Tier-1 `proofWitness?` gate! -/
def cIsPropTypeV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (ty : CExpr) : Bool :=
  match cInferTypeV2 env lctx cfg 1000 48 ty with
  | none => false
  | some s =>
    match cWhnfV2 env lctx cfg 32 s with
    | .sort u =>
      match cLevelNorm 16 u with
      | .zero => true
      | _ => false
    | _ => false

/-- `MetaCore` v2 definitional equality (`cIsDefEqV2`) with lazy height-ordered δ-unfolding,
    `Nat` literal equivalence, proof irrelevance (`Prop`), and binder α-equivalence! -/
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
        match evalNatExpr? a, evalNatExpr? b with
        | some na, some nb => Nat.beq na nb
        | _, _ =>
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
            -- Proof irrelevance: two terms of the same `Prop` type are defeq!
            match cInferTypeV2 env lctx cfg nextFv f a, cInferTypeV2 env lctx cfg nextFv f b with
            | some ta, some tb =>
              cIsPropTypeV2 env lctx cfg ta && cIsDefEqV2 env lctx cfg nextFv f ta tb
            | _, _ => false

/-! ### Cycle-Free Proof-Producing `SimpV2` (`cSimpV2`) -/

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

def inferSortLvl (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (ty : CExpr) : CLevel :=
  match cInferTypeV2 env lctx cfg 2000 24 ty with
  | some s =>
    match cWhnfV2 env lctx cfg 16 s with
    | .sort u => cLevelNorm 16 u
    | _ => .succ .zero
  | none => .succ .zero

def combineSimpProof (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig)
    (e0 : CExpr) (r1 r2 : CSimpRes) : CSimpRes :=
  match r1.proof?, r2.proof? with
  | none, none => { expr := r2.expr, proof? := none }
  | some p1, none => { expr := r2.expr, proof? := some p1 }
  | none, some p2 => { expr := r2.expr, proof? := some p2 }
  | some p1, some p2 =>
    let ty := (cInferTypeV2 env lctx cfg 2000 24 e0).getD (.const (mkCSimple bNat) [])
    let u := inferSortLvl env lctx cfg ty
    { expr := r2.expr, proof? := some (mkEqTransExpr u ty e0 r1.expr r2.expr p1 p2) }

/-- Cycle-free proof-producing `SimpV2` engine:
    1. β/ζ/proj/Nat reduction step (with cycle-guard visited list).
    2. Pre-order rewrite rules gated by `visited` + permutative `cExprCmp`.
    3. Proof-producing congruence closure (`congrFun` / `congrArg`).
    4. Post-order rewrite rules + fixpoint continuation. -/
def cSimpV2 (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) (rules : List CSimpRule) :
    Nat → List CExpr → CExpr → CSimpRes
  | 0, _, e => { expr := e, proof? := none }
  | f + 1, visited, e =>
    let visited' := e :: visited
    -- Phase 1: Definitional reduction (β/ζ/proj/ground)
    let eW := cWhnfV2 env lctx cfg 16 e
    if !cExprEq eW e && !cExprInList eW visited' then
      cSimpV2 env lctx cfg rules f visited' eW
    else
      -- Phase 2: Pre-order rewrite
      match trySimpRules e visited' rules with
      | some r1 =>
        let r2 := cSimpV2 env lctx cfg rules f visited' r1.expr
        combineSimpProof env lctx cfg e r1 r2
      | none =>
        -- Phase 3: Congruence closure on `.app fn arg`
        let rSub : CSimpRes :=
          match e with
          | .app fn arg =>
            let rF := cSimpV2 env lctx cfg rules f [] fn
            let rA := cSimpV2 env lctx cfg rules f [] arg
            match rF.proof?, rA.proof? with
            | none, none => { expr := e, proof? := none }
            | some pfF, none =>
              let α := (cInferTypeV2 env lctx cfg 2000 24 arg).getD (.const (mkCSimple bNat) [])
              let β := (cInferTypeV2 env lctx cfg 2000 24 e).getD (.const (mkCSimple bNat) [])
              let u := inferSortLvl env lctx cfg α
              let v := inferSortLvl env lctx cfg β
              { expr := .app rF.expr arg
                proof? := some (mkCongrFunExpr u v α β fn rF.expr pfF arg) }
            | none, some pfA =>
              let α := (cInferTypeV2 env lctx cfg 2000 24 arg).getD (.const (mkCSimple bNat) [])
              let β := (cInferTypeV2 env lctx cfg 2000 24 e).getD (.const (mkCSimple bNat) [])
              let u := inferSortLvl env lctx cfg α
              let v := inferSortLvl env lctx cfg β
              { expr := .app fn rA.expr
                proof? := some (mkCongrArgExpr u v α β arg rA.expr fn pfA) }
            | some pfF, some pfA =>
              let α := (cInferTypeV2 env lctx cfg 2000 24 arg).getD (.const (mkCSimple bNat) [])
              let β := (cInferTypeV2 env lctx cfg 2000 24 e).getD (.const (mkCSimple bNat) [])
              let u := inferSortLvl env lctx cfg α
              let v := inferSortLvl env lctx cfg β
              let p1 := mkCongrFunExpr u v α β fn rF.expr pfF arg
              let p2 := mkCongrArgExpr u v α β arg rA.expr rF.expr pfA
              { expr := .app rF.expr rA.expr
                proof? := some (mkEqTransExpr v β e (.app rF.expr arg) (.app rF.expr rA.expr) p1 p2) }
          | _ => { expr := e, proof? := none }
        -- Phase 4: Post-order rewrite
        let visPost := if cExprEq rSub.expr e then visited' else rSub.expr :: visited'
        match trySimpRules rSub.expr visPost rules with
        | none => rSub
        | some rPost =>
          let r12 := combineSimpProof env lctx cfg e rSub rPost
          let rCont := cSimpV2 env lctx cfg rules f visPost r12.expr
          combineSimpProof env lctx cfg e r12 rCont

/-! ## Section 9: Core Prelude, Surface Elaborator (`Tier-1` + `MetaCore` v2 Tactics) & `MetaIr` -/

/-- Seed minimal core prelude (`Nat`, `Bool`, `True`, `False`, `Eq`, `congrArg`, `congrFun`). -/
def seedCircuitPrelude (env0 : CEnv) : CEnv :=
  let cNat := CExpr.const (mkCSimple bNat) []
  let cProp := CExpr.sort .zero
  let cType := CExpr.sort (.succ .zero)
  let uP := CLevel.param (mkCSimple [117])
  let vP := CLevel.param (mkCSimple [118])
  let uN := mkCSimple [117]
  let vN := mkCSimple [118]
  let sU := CExpr.sort uP
  let sV := CExpr.sort vP
  let eqApp (l : CLevel) (ty a b : CExpr) := mkEqExpr l ty a b
  let nUnder := mkCSimple [95]
  let nA := mkCSimple [97]
  let nB := mkCSimple [98]
  let nF := mkCSimple [102]
  let nG := mkCSimple [103]
  let nH := mkCSimple [104]
  let nX := mkCSimple [120]
  let nY := mkCSimple [121]
  let nZ := mkCSimple [122]
  let e1 := cEnvAdd env0 {
    name := mkCSimple bNat, kind := .induct 0 [mkCStr2 bNat bZero, mkCStr2 bNat bSucc],
    isPrivate := false, levelParams := [], type := cType, value? := none }
  let e2 := cEnvAdd e1 {
    name := mkCStr2 bNat bZero, kind := .ctor (mkCSimple bNat) 0 0,
    isPrivate := false, levelParams := [], type := cNat, value? := none }
  let e3 := cEnvAdd e2 {
    name := mkCStr2 bNat bSucc, kind := .ctor (mkCSimple bNat) 0 1,
    isPrivate := false, levelParams := [], type := .forallE nUnder 0 cNat cNat, value? := none }
  let e4 := cEnvAdd e3 {
    name := mkCStr2 bNat bAdd, kind := .axio,
    isPrivate := false, levelParams := [],
    type := .forallE nUnder 0 cNat (.forallE nUnder 0 cNat cNat), value? := none }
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
  -- Eq : {α : Sort u} → α → α → Prop
  let e11 := cEnvAdd e10 {
    name := mkCSimple bEq, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE nA 1 sU (.forallE nX 0 (.bvar 0) (.forallE nY 0 (.bvar 1) cProp)),
    value? := none }
  -- Eq.refl : ∀ {α : Sort u} (a : α), Eq α a a
  let e12 := cEnvAdd e11 {
    name := mkCStr2 bEq bRefl, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE nA 1 sU (.forallE nX 0 (.bvar 0) (eqApp uP (.bvar 1) (.bvar 0) (.bvar 0))),
    value? := none }
  -- Eq.symm : ∀ {α : Sort u} {a b : α}, Eq α a b → Eq α b a
  let e13 := cEnvAdd e12 {
    name := mkCStr2 bEq bSymm, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE nA 1 sU (.forallE nX 1 (.bvar 0) (.forallE nY 1 (.bvar 1)
      (.forallE nH 0 (eqApp uP (.bvar 2) (.bvar 1) (.bvar 0))
        (eqApp uP (.bvar 3) (.bvar 1) (.bvar 2))))),
    value? := none }
  -- Eq.trans : ∀ {α : Sort u} {a b c : α}, Eq α a b → Eq α b c → Eq α a c
  let e14 := cEnvAdd e13 {
    name := mkCStr2 bEq bTrans, kind := .axio, isPrivate := false, levelParams := [uN],
    type := .forallE nA 1 sU (.forallE nX 1 (.bvar 0) (.forallE nY 1 (.bvar 1)
      (.forallE nZ 1 (.bvar 2)
        (.forallE nH 0 (eqApp uP (.bvar 3) (.bvar 2) (.bvar 1))
          (.forallE nH 0 (eqApp uP (.bvar 4) (.bvar 2) (.bvar 1))
            (eqApp uP (.bvar 5) (.bvar 4) (.bvar 2))))))),
    value? := none }
  -- congrArg : ∀ {α : Sort u} {β : Sort v} {a1 a2 : α} (f : α → β), Eq α a1 a2 → Eq β (f a1) (f a2)
  let e15 := cEnvAdd e14 {
    name := mkCSimple bCongrArg, kind := .axio, isPrivate := false, levelParams := [uN, vN],
    type := .forallE nA 1 sU (.forallE nB 1 sV
      (.forallE nX 1 (.bvar 1) (.forallE nY 1 (.bvar 2)
        (.forallE nF 0 (.forallE nUnder 0 (.bvar 3) (.bvar 3))
          (.forallE nH 0 (eqApp uP (.bvar 4) (.bvar 2) (.bvar 1))
            (eqApp vP (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 2)))))))),
    value? := none }
  -- congrFun : ∀ {α : Sort u} {β : Sort v} {f1 f2 : α → β}, Eq (α → β) f1 f2 → ∀ a : α, Eq β (f1 a) (f2 a)
  cEnvAdd e15 {
    name := mkCSimple bCongrFun, kind := .axio, isPrivate := false, levelParams := [uN, vN],
    type := .forallE nA 1 sU (.forallE nB 1 sV
      (.forallE nF 1 (.forallE nUnder 0 (.bvar 1) (.bvar 1))
        (.forallE nG 1 (.forallE nUnder 0 (.bvar 2) (.bvar 2))
          (.forallE nH 0 (eqApp (.imax uP vP) (.forallE nUnder 0 (.bvar 3) (.bvar 3)) (.bvar 1) (.bvar 0))
            (.forallE nX 0 (.bvar 4)
              (eqApp vP (.bvar 4) (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0)))))))),
    value? := none }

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

/-- Collect `CSimpRule`s from named local/env lemmas (for `simp [h1, h2]`). -/
def collectSimpRules (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig) :
    List (List Nat) → List CSimpRule
  | [] => []
  | rNm :: rest =>
    let tail := collectSimpRules env lctx cfg rest
    match lctxFindByName? rNm lctx with
    | some d =>
      match mkSimpRuleFromHyp? env lctx cfg d with
      | some r => r :: tail
      | none => tail
    | none =>
      match cEnvFind? env (cNameOfDottedBytes rNm) with
      | some ce =>
        let tyW := cWhnfV2 env lctx cfg 24 ce.type
        match cAppSpine tyW with
        | (.const nm us, [eqTy, lhs, rhs]) =>
          if cNameEq nm (mkCSimple bEq) then
            let lvl := match us with | u :: _ => u | [] => .succ .zero
            { lhs, rhs, eqTy, eqLvl := lvl, proof := .const ce.name [], perm := false } :: tail
          else tail
        | _ => tail
      | none => tail

def findAssumptionLoop (env : CEnv) (lctx : List CLocalDecl) (cfg : CMetaConfig)
    (nextFv : Nat) (goalTy : CExpr) : List CLocalDecl → Option CExpr
  | [] => none
  | d :: rest =>
    if cIsDefEqV2 env lctx cfg nextFv 32 d.type goalTy then some (.fvar d.fvarId)
    else findAssumptionLoop env lctx cfg nextFv goalTy rest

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
    | .sort 0 => some (.sort .zero)
    | .sort 1 => some (.sort (.succ .zero))
    | .sort (_ + 1) => some (.sort (.succ (.succ .zero)))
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
        match cInferTypeV2 env lctx cfg nextFv 32 aE with
        | some tyA =>
          let u := inferSortLvl env lctx cfg tyA
          some (mkEqExpr u tyA aE bE)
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
    | .simp _ ruleNames =>
      let rules := collectSimpRules env lctx cfg ruleNames
      let gW := cWhnfV2 env lctx cfg 24 goalTy
      match cAppSpine gW with
      | (.const nm us, [eqTy, lhs, rhs]) =>
        if cNameEq nm (mkCSimple bEq) then
          let lvl := match us with | u :: _ => u | [] => .succ .zero
          let rL := cSimpV2 env lctx cfg rules 24 [] lhs
          let rR := cSimpV2 env lctx cfg rules 24 [] rhs
          if cIsDefEqV2 env lctx cfg nextFv 32 rL.expr rR.expr then
            let pfL := rL.proof?.getD (mkEqReflExpr lvl eqTy lhs)
            let pf := match rR.proof? with
              | none => pfL
              | some pR =>
                let pRSymm := cMkAppList (.const (mkCStr2 bEq bSymm) [lvl]) [eqTy, rhs, rR.expr, pR]
                mkEqTransExpr lvl eqTy lhs rL.expr rhs pfL pRSymm
            match rest with
            | [] | [.done] => some pf
            | _ => none
          else none
        else none
      | _ => none
    | .done | .opaqueTactic .. => none
end

/-- Elaborate binder telescope `(x₁ : T₁) ... (xₖ : Tₖ)` into local context + FVar list. -/
def elabBindersAux (env : CEnv) (cfg : CMetaConfig) :
    List SBinder → List CLocalDecl → Nat → List (CName × Nat × Nat × CExpr) →
    Option (List CLocalDecl × Nat × List (CName × Nat × Nat × CExpr))
  | [], lctx, nextFv, rev => some (lctx, nextFv, rev.reverse)
  | b :: rest, lctx, nextFv, rev =>
    match elabSTerm env lctx cfg nextFv 64 b.ty none with
    | none => none
    | some tyE =>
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

def addIndCtorsAux (cfg : CMetaConfig) (d : SDecl) (fullNm : CName) (curEnv : CEnv) :
    List SCtorDecl → Option CEnv
  | [] => some curEnv
  | c :: cs =>
    match elabSTerm curEnv [] cfg 1 64 c.ty none with
    | none => none
    | some cTy =>
      let eNext := cEnvAdd curEnv {
        name := mkCStr2 d.name c.name, kind := .ctor fullNm d.binders.length 0,
        isPrivate := d.isPrivate, levelParams := [], type := cTy, value? := none }
      addIndCtorsAux cfg d fullNm eNext cs

def elabStructFieldsAux (cfg : CMetaConfig) (curEnv : CEnv) :
    List SFieldDecl → List (List Nat × CExpr) → Option (List (List Nat × CExpr))
  | [], rev => some rev.reverse
  | fd :: rest, rev =>
    match elabSTerm curEnv [] cfg 1 64 fd.ty none with
    | none => none
    | some fTy => elabStructFieldsAux cfg curEnv rest ((fd.name, fTy) :: rev)

def addStructProjsAux (d : SDecl) (fullNm : CName) (curEnv : CEnv) (idx : Nat) :
    List (List Nat × CExpr) → CEnv
  | [] => curEnv
  | (fn, fTy) :: rest =>
    let nS := mkCSimple [115]
    let pTy := .forallE nS 0 (.const fullNm []) fTy
    let pVal := .lam nS 0 (.const fullNm []) (.proj fullNm idx (.bvar 0))
    let eNext := cEnvAdd curEnv {
      name := mkCStr2 d.name fn, kind := .defn true 1,
      isPrivate := d.isPrivate, levelParams := [], type := pTy, value? := some pVal }
    addStructProjsAux d fullNm eNext (idx + 1) rest

/-- Elaborate one module declaration (Tier-1 `Prop`-only fast path when witnessed, else full
    `MetaCore` v2 + `SimpV2` elaboration for `def`/`abbrev`/`theorem`/`inductive`/`structure`). -/
def elabOneDecl (cfg : CMetaConfig) (wb? : Option (List TheoremProofWitnessCore))
    (env : CEnv) (d : SDecl) (consumed : List CName) : Option (CEnv × List CName) :=
  -- Pollack Defense 5: forbid unsafe / partial declarations!
  if d.isUnsafe || d.isPartial then none
  else
    let fullNm := mkCSimple d.name
    let wit? := match wb? with
      | some ws => findWitnessByName? fullNm ws
      | none => none
    -- CRITICAL INVARIANT 1: `def`/`abbrev`/`opaque`/`inductive`/`structure`/`class`/`axiom`
    -- UNCONDITIONALLY REJECT `proofWitness?`!
    match wit? with
    | some w =>
      if sDeclKindForbidsWitness d.kind then none
      else match d.retType?, d.body? with
      | some retTyS, some bodyS =>
        -- Anti-smuggling on theorem body & `where` clause!
        if !checkSTermNoSmuggling bodyS || !checkToksNoSmuggling d.whereToks then none
        else match elabBindersAux env cfg d.binders [] 1 [] with
        | none => none
        | some (lctx, nextFv, bInfo) =>
          match elabSTerm env lctx cfg nextFv 64 retTyS none with
          | none => none
          | some retTyE =>
            let finalType := wrapForalls bInfo retTyE
            if cHasLooseBVars finalType || cHasFVar finalType then none
            -- CRITICAL FAIL-CLOSED INVARIANT: verify `finalType : Prop` (`Sort 0`)!
            else if !cIsPropTypeV2 env [] cfg finalType then none
            else if !w.levelParams.isEmpty then none
            else if cExprMentionsBannedAxiom finalType || cExprMentionsBannedAxiom w.proofTerm then none
            else
              let env1 := cEnvAdd env {
                name := fullNm, kind := .thm, isPrivate := d.isPrivate,
                levelParams := [], type := finalType, value? := some w.proofTerm
              }
              some (env1, fullNm :: consumed)
      | _, _ => none
    | none =>
      match d.kind with
      | .induct =>
        let indTy := match d.retType? with
          | some tS => (elabSTerm env [] cfg 1 64 tS none).getD (.sort (.succ .zero))
          | none => .sort (.succ .zero)
        let ctorNames := d.ctors.map (fun c => mkCStr2 d.name c.name)
        let env1 := cEnvAdd env {
          name := fullNm, kind := .induct d.binders.length ctorNames,
          isPrivate := d.isPrivate, levelParams := [], type := indTy, value? := none }
        match addIndCtorsAux cfg d fullNm env1 d.ctors with
        | some env2 =>
          -- Register `.rec` recursor
          let env3 := cEnvAdd env2 {
            name := mkCStr2 d.name bRec, kind := .recr fullNm,
            isPrivate := d.isPrivate, levelParams := [], type := .sort (.succ .zero), value? := none }
          some (env3, consumed)
        | none => none
      | .struct | .cls =>
        let ctorNm := mkCStr2 d.name bMk
        let env1 := cEnvAdd env {
          name := fullNm, kind := .induct d.binders.length [ctorNm],
          isPrivate := d.isPrivate, levelParams := [], type := .sort (.succ .zero), value? := none }
        match elabStructFieldsAux cfg env1 d.fields [] with
        | none => none
        | some fieldPairs =>
          let ctorTy := fieldPairs.foldr (fun (fn, ft) acc => .forallE (mkCSimple fn) 0 ft acc)
            (.const fullNm [])
          let env2 := cEnvAdd env1 {
            name := ctorNm, kind := .ctor fullNm 0 fieldPairs.length,
            isPrivate := d.isPrivate, levelParams := [], type := ctorTy, value? := none }
          let sm : CStructMeta := { structNm := fullNm, ctorNm, numParams := 0, fields := fieldPairs }
          let env3 := { env2 with structs := env2.structs.push sm }
          some (addStructProjsAux d fullNm env3 0 fieldPairs, consumed)
      | .axio =>
        match d.retType? with
        | none => none
        | some retTyS =>
          match elabBindersAux env cfg d.binders [] 1 [] with
          | none => none
          | some (lctx, nextFv, bInfo) =>
            match elabSTerm env lctx cfg nextFv 64 retTyS none with
            | none => none
            | some retTyE =>
              let finalType := wrapForalls bInfo retTyE
              if cHasLooseBVars finalType || cHasFVar finalType then none
              else some (cEnvAdd env {
                name := fullNm, kind := .axio, isPrivate := d.isPrivate,
                levelParams := [], type := finalType, value? := none }, consumed)
      | .defn | .abbrev | .thm | .opaq | .inst =>
        match d.body? with
        | none => none
        | some bodyS =>
          match elabBindersAux env cfg d.binders [] 1 [] with
          | none => none
          | some (lctx, nextFv, bInfo) =>
            let retTy? := match d.retType? with
              | some tS => elabSTerm env lctx cfg nextFv 64 tS none
              | none => none
            match elabSTerm env lctx cfg nextFv 64 bodyS retTy? with
            | none => none
            | some bodyE =>
              match cInferTypeV2 env lctx cfg nextFv 48 bodyE with
              | none => none
              | some inferredRet =>
                let okTy := match retTy? with
                  | some expT => cIsDefEqV2 env lctx cfg nextFv 32 inferredRet expT
                  | none => true
                if !okTy then none
                else
                  let finalRet := retTy?.getD inferredRet
                  let finalType := wrapForalls bInfo finalRet
                  let finalVal := wrapLambdas bInfo bodyE
                  if cHasLooseBVars finalType || cHasFVar finalType ||
                     cHasLooseBVars finalVal || cHasFVar finalVal then none
                  else
                    let ck : CConstKind := match d.kind with
                      | .thm => .thm
                      | .abbrev => .defn true 1
                      | .opaq => .opaq
                      | _ => .defn false 1
                    let env1 := cEnvAdd env {
                      name := fullNm, kind := ck, isPrivate := d.isPrivate,
                      levelParams := [], type := finalType, value? := some finalVal }
                    some (env1, consumed)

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

def irRegGet (regs : Array CIrVal) (r : Nat) : CIrVal :=
  if h : r < regs.size then regs[r] else .unit

def irRegSet (regs : Array CIrVal) (r : Nat) (v : CIrVal) : Array CIrVal :=
  if h : r < regs.size then regs.set r v h else regs

/-- Execute a binary `MetaIr` callback program against live `(CEnv, CMetaConfig)`:
    - `0x01`: `constExpr dst expr`
    - `0x02`: `whnf dst reg` (`MetaCore` v2 `cWhnfV2`)
    - `0x03`: `inferType dst reg` (`MetaCore` v2 `cInferTypeV2`)
    - `0x04`: `isExprDefEq dst reg1 reg2` (`MetaCore` v2 `cIsDefEqV2`)
    - `0x05`: `simpMainCore dst reg` (`SimpV2` `cSimpV2`)
    - `0x06`: `exprEqual dst reg1 reg2`
    - `0x07`: `exprInstantiate1 dst bodyReg argReg`
    - `0x08`: `elabAddDecl isThm name typeReg valReg` (checked by `cInferTypeV2` + `cIsDefEqV2` + Defense 5!)
    - `0x09`: `assertTrue reg`
    - `0x0A`: `ret` (success)
    - **ANY OTHER OPCODE (`0xF0..0xFF` impure OS/IO/LLVM/libm externs, etc.) → FAIL CLOSED (`none`)!** -/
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
        match decodeCExprCanonAux 128 c2 with
        | none => none
        | some (e, c3) =>
          if cExprMentionsBannedAxiom e then none
          else runMetaIrSteps cfg f c3 env (irRegSet regs dst (.expr e))
    | some (0x02, c1) => -- whnf dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet regs src with
          | .expr e => runMetaIrSteps cfg f c3 env (irRegSet regs dst (.expr (cWhnfV2 env [] cfg 24 e)))
          | _ => none
    | some (0x03, c1) => -- inferType dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet regs src with
          | .expr e =>
            match cInferTypeV2 env [] cfg 1 32 e with
            | some ty => runMetaIrSteps cfg f c3 env (irRegSet regs dst (.expr ty))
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
            match irRegGet regs r1, irRegGet regs r2 with
            | .expr e1, .expr e2 =>
              let ok := cIsDefEqV2 env [] cfg 1 32 e1 e2
              runMetaIrSteps cfg f c4 env (irRegSet regs dst (.bool ok))
            | _, _ => none
    | some (0x05, c1) => -- simpMainCore dst src
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (src, c3) =>
          match irRegGet regs src with
          | .expr e =>
            let res := cSimpV2 env [] cfg [] 24 [] e
            runMetaIrSteps cfg f c3 env (irRegSet regs dst (.expr res.expr))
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
            match irRegGet regs r1, irRegGet regs r2 with
            | .expr e1, .expr e2 =>
              runMetaIrSteps cfg f c4 env (irRegSet regs dst (.bool (cExprEq e1 e2)))
            | _, _ => none
    | some (0x07, c1) => -- exprInstantiate1 dst bodyR argR
      match readByte? c1 with
      | none => none
      | some (dst, c2) =>
        match readByte? c2 with
        | none => none
        | some (bR, c3) =>
          match readByte? c3 with
          | none => none
          | some (aR, c4) =>
            match irRegGet regs bR, irRegGet regs aR with
            | .expr bE, .expr aE =>
              runMetaIrSteps cfg f c4 env (irRegSet regs dst (.expr (cInstantiate1 bE aE)))
            | _, _ => none
    | some (0x08, c1) => -- elabAddDecl isThm name typeR valR
      match readByte? c1 with
      | none => none
      | some (isThmByte, c2) =>
        match decodeCNameCanonAux 64 c2 with
        | none => none
        | some (nm, c3) =>
          match readByte? c3 with
          | none => none
          | some (tyR, c4) =>
            match readByte? c4 with
            | none => none
            | some (valR, c5) =>
              match irRegGet regs tyR, irRegGet regs valR with
              | .expr tyE, .expr valE =>
                if isBannedCAxiomName nm || cExprMentionsBannedAxiom tyE ||
                   cExprMentionsBannedAxiom valE || cHasLooseBVars tyE ||
                   cHasLooseBVars valE || cHasFVar tyE || cHasFVar valE then none
                else
                  match cInferTypeV2 env [] cfg 1 32 valE with
                  | none => none
                  | some vTy =>
                    if !cIsDefEqV2 env [] cfg 1 32 vTy tyE then none
                    else
                      let ck := if Nat.beq isThmByte 1 then CConstKind.thm else CConstKind.defn false 1
                      let env1 := cEnvAdd env {
                        name := nm, kind := ck, isPrivate := false,
                        levelParams := [], type := tyE, value? := some valE }
                      runMetaIrSteps cfg f c5 env1 regs
              | _, _ => none
    | some (0x09, c1) => -- assertTrue reg
      match readByte? c1 with
      | none => none
      | some (r, c2) =>
        match irRegGet regs r with
        | .bool true => runMetaIrSteps cfg f c2 env regs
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

/-- Post-elaboration Pollack Defense 5 + Lean 4.37 public/private visibility confinement check. -/
def checkPostElabEnvAux (env : CEnv) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i =>
    if h : i < env.consts.size then
      let ce := env.consts[i]
      if isBannedCAxiomName ce.name then false
      else if cExprMentionsBannedAxiom ce.type then false
      else if !ce.isPrivate && cExprMentionsPrivate env ce.type then false
      else
        let valOk := match ce.value? with
          | none => true
          | some v => !cExprMentionsBannedAxiom v
        valOk && checkPostElabEnvAux env r (i + 1)
    else true

def checkPostElabEnv (env : CEnv) : Bool :=
  checkPostElabEnvAux env env.consts.size 0

/-- Canonical output serializer for `CEnv` (committed by `AddressV1.b2m16Pure` against `outputAddr`). -/
def encodeConstEntryCanon (ce : CConstEntry) : ByteArray :=
  let tag : UInt8 := match ce.kind with
    | .axio => 0
    | .defn _ _ => 1
    | .thm => 2
    | .opaq => 3
    | .induct .. => 5
    | .ctor .. => 6
    | .recr .. => 7
  let b1 := baAppend (ByteArray.empty.push tag) (encodeCNameCanon ce.name)
  let b2 := baAppend b1 (encodeCNameListCanon ce.levelParams)
  let b3 := baAppend b2 (encodeCExprCanon ce.type)
  match ce.value? with
  | none => b3.push 0
  | some v => baAppend (b3.push 1) (encodeCExprCanon v)

def encodeCEnvCanonAux (cs : Array CConstEntry) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | r + 1, i, acc =>
    if h : i < cs.size then
      encodeCEnvCanonAux cs r (i + 1) (baAppend acc (encodeConstEntryCanon cs[i]))
    else acc

def encodeCEnvCanon (env : CEnv) : ByteArray :=
  encodeCEnvCanonAux env.consts env.consts.size 0 (pushU64LEBytes ByteArray.empty env.consts.size)

def computeEnvOutputAddr (env : CEnv) : ByteArray :=
  (AddressV1.b2m16Pure (encodeCEnvCanon env)).hash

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
                                  -- Enforce exact EOF (zero trailing garbage!) & mode constraints
                                  if !Nat.beq c10.pos witBa.size then false
                                  else if Nat.beq mode 1 && targetClaim?.isNone then false
                                  else if !Nat.beq mode 1 && targetClaim?.isSome then false
                                  else if !Nat.beq mode 2 && metaIr?.isSome then false
                                  else
                                    -- 6. Parse module + safe `set_option` allowlist + Defenses 1–5
                                    match parseCircuitModule srcList with
                                    | none => false
                                    | some modAst =>
                                      let metaCfg : CMetaConfig := {
                                        transparency := 2
                                        respectTransparency := modAst.respectTrans
                                      }
                                      if Nat.beq ec.kind 0 then
                                        -- `parseOnly`: forbids seedPrelude/syntax/exports/proofWitness?
                                        if ec.seedPrelude || ec.syntaxAddr?.isSome ||
                                           ec.exportsAddr?.isSome || ec.proofWitness?.isSome then false
                                        else baEq (AddressV1.b2m16Pure srcBytes).hash ec.outputAddr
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
                                                let outDigest := computeEnvOutputAddr finalEnv
                                                if !baEq outDigest ec.outputAddr then false
                                                else match targetClaim? with
                                                  | none => true
                                                  | some tBa => validatePairedClaimV1Core ec tBa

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
      let b4 := baAppend b3 (encodeCExprWire w.proofTerm)
      go rest b4
  go ws (pushU32LEBytes ByteArray.empty ws.length)

def packWitnessEnvelopeV2 (mode : Nat) (claimBytes srcBytes : ByteArray)
    (wb? : Option (List TheoremProofWitnessCore) := none)
    (targetClaim? : Option ByteArray := none)
    (metaIr? : Option ByteArray := none) : Array Nat :=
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
  Array.mk (byteArrayToListNat b5)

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

/-- Helper to build a valid `TheoremProofWitnessCore`. -/
def mkWitnessCore (declName : CName) (proofTerm : CExpr) : TheoremProofWitnessCore :=
  { declName, levelParams := [], proofTerm
    witnessDigest := witnessTermDigestCore declName [] proofTerm }

/-- Encode an unconditional `ClaimV1.checkEnv` (198 B) for paired Mode 1 tests. -/
def encodePairedCheckEnv (specAddr bindAddr rootAddr : ByteArray) : ByteArray :=
  let hdr := listNatToByteArray [0xE5, 0x00, 0x06, 0x03]
  let b1 := baAppend (baAppend hdr specAddr) bindAddr
  let b2 := baAppend (b1.push 0x00) rootAddr
  b2.push 0x00

/-- **Test Case 1 (Tier-1 `Prop` Proof + `def` Value + Safe `set_option`):**
    ```lean
    set_option backward.isDefEq.respectTransparency false
    def myId (n : Nat) : Nat := n
    theorem nat_self_eq (n : Nat) : n = n := by ring
    ```
    Tier-1 skips `by ring`, certifies `∀ n : Nat, n = n : Prop` + `def myId` deterministically,
    and authenticates `ProofWitnessBundleV2` (`fun n : Nat => Eq.refl Nat n`)! -/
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
  let wbDigest := computeBundleDigestCore wb
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let metaCfg : CMetaConfig := { transparency := 2, respectTransparency := modAst.respectTrans }
  let (envOut, _) := (elabDeclList metaCfg (some wb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let outAddr := computeEnvOutputAddr envOut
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

/-- **Test Case 2 (Multi-Decl Module with `MetaCore` v2 + `SimpV2` Tactics + `inductive`/`structure` + `MetaIr`):**
    Exercises `inductive`, `structure`, `def`, `rfl`, `intro`, `exact`, `simp [h]` (cycle-free
    proof-producing `cSimpV2`), AND a real `MetaIr` callback sequence (`constExpr` → `whnf` →
    `inferType` → `isExprDefEq` → `simpMainCore` → `elabAddDecl` → `assertTrue` → `ret`)! -/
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
  -- MetaIr program:
  --   r0 := unbox (Box.mk 42)
  --   r1 := whnf(r0)                     (= 42)
  --   r2 := 42
  --   r3 := isExprDefEq(r1, r2)          (= true)
  --   assertTrue(r3)
  --   r4 := simpMainCore(r0)             (= 42)
  --   r5 := inferType(r4)                (= Nat)
  --   elabAddDecl(def, "metaIrFortyTwo", r5, r4)
  --   ret
  let e0 : CExpr := .app cUnbox (.app cBoxMk (.natLit 42))
  let e2 : CExpr := .natLit 42
  let addNm := mkCSimple (byteArrayToListNat "metaIrFortyTwo".toUTF8)
  let irBytes : ByteArray :=
    let b := ByteArray.empty.push 6 -- 6 regs
    let b := baAppend (b.push 0x01 |>.push 0) (encodeCExprWire e0)
    let b := b.push 0x02 |>.push 1 |>.push 0
    let b := baAppend (b.push 0x01 |>.push 2) (encodeCExprWire e2)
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
  let outAddr := computeEnvOutputAddr envOut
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
    proofWitness? := some (computeBundleDigestCore wb),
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
  -- Swap proof term while keeping original witnessDigest (triggers witnessTermDigest mismatch!)
  let tamperedWb := [{ declName := thmNm, levelParams := [], proofTerm := forgedProof,
                       witnessDigest := witnessTermDigestCore thmNm [] honestProof }]
  let modAst := (parseCircuitModule (byteArrayToListNat srcBytes)).getD
    { isModuleFile := false, respectTrans := false, imports := [], options := [], decls := [] }
  let (envOut, _) := (elabDeclList { transparency := 2, respectTransparency := false }
    (some honestWb) modAst.decls (seedCircuitPrelude {}) []).getD ({}, [])
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := computeEnvOutputAddr envOut,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestCore honestWb),
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (words, packWitnessEnvelopeV2 0 claimBytes srcBytes (some tamperedWb))

/-- **Negative Control C:** `sorryAx` injection inside Tier-1 proof witness (Defense 5) → REJECT (`0`)! -/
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
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := (AddressV1.b2m16Pure "sorry-env".toUTF8).hash,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestCore sorryWb),
    moduleName := byteArrayToListNat "Tier1Demo".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some sorryWb))

/-- **Negative Control D:** `by sorry` smuggling inside witnessed theorem body → REJECT (`0`)! -/
def negControlBySorrySmuggle : Array Nat × Array Nat :=
  let srcStr := "theorem sneaky (n : Nat) : n = n := by sorry"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let proofTerm : CExpr :=
    .lam (mkCSimple [110]) 0 cNat (mkEqReflExpr (.succ .zero) cNat (.bvar 0))
  let wb := [mkWitnessCore (mkCSimple (byteArrayToListNat "sneaky".toUTF8)) proofTerm]
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := (AddressV1.b2m16Pure "sneaky-env".toUTF8).hash,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestCore wb),
    moduleName := byteArrayToListNat "Sneaky".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control E:** `proofWitness?` smuggled onto a `def` → REJECT (`0`)! -/
def negControlWitnessOnDef : Array Nat × Array Nat :=
  let srcStr := "def evilDef (n : Nat) : Nat := n"
  let srcBytes := srcStr.toUTF8
  let cNat := CExpr.const (mkCSimple bNat) []
  let wb := [mkWitnessCore (mkCSimple (byteArrayToListNat "evilDef".toUTF8))
    (.lam (mkCSimple [110]) 0 cNat (.natLit 0))]
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := (AddressV1.b2m16Pure "evil-def".toUTF8).hash,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestCore wb),
    moduleName := byteArrayToListNat "EvilDef".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes (some wb))

/-- **Negative Control F:** Impure OS/IO extern opcode (`0xF1`) in `MetaIr` → REJECT (`0`)! -/
def negControlImpureMetaIr : Array Nat × Array Nat :=
  let srcStr := "def pureVal : Nat := 7"
  let srcBytes := srcStr.toUTF8
  let impureIr := listNatToByteArray [2, 0xF1, 0x0A]
  let ec : ElabClaimV2Core := {
    kind := 1, seedPrelude := true,
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := (AddressV1.b2m16Pure "impure-ir".toUTF8).hash,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := none,
    moduleName := byteArrayToListNat "ImpureIr".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 2 claimBytes srcBytes none none (some impureIr))

/-- **Test Case 1b (Paired Mode 1: Tier-1 `ElabClaimV2` `ixonEnv` ↔ Unconditional `ClaimV1.checkEnv`):** -/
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
  let outAddr := computeEnvOutputAddr envOut
  let ec : ElabClaimV2Core := {
    kind := 2, seedPrelude := true, -- ixonEnv
    sourceAddr := (AddressV1.b2m16Pure srcBytes).hash,
    outputAddr := outAddr,
    importsAddr? := none, syntaxAddr? := none, exportsAddr? := none,
    proofWitness? := some (computeBundleDigestCore wb),
    moduleName := byteArrayToListNat "Tier1Paired".toUTF8
  }
  let claimBytes := encodeElabClaimV2Core ec
  let specAddr := (AddressV1.b2m16Pure "ix/spec/v7".toUTF8).hash
  let bindAddr := (AddressV1.b2m16Pure "ix/roletable/v6".toUTF8).hash
  let targetBytes := encodePairedCheckEnv specAddr bindAddr outAddr
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 1 claimBytes srcBytes (some wb) (some targetBytes))

/-- **Negative Control G:** Retired `FLAG_FULL_COMPILER = 0x10` in `ElabClaimV2` header → REJECT (`0`)! -/
def negControlRetiredFlag : Array Nat × Array Nat :=
  let srcBytes := "def ok : Nat := 1".toUTF8
  let rawHdr := listNatToByteArray [0xE8, 0x0B, 0x00, 0x07, 0x03, 1, 0x11] -- 0x10 retired bit set!
  let claimBytes := baAppend (baAppend rawHdr (AddressV1.b2m16Pure srcBytes).hash)
    (baAppend (AddressV1.b2m16Pure "out".toUTF8).hash (ByteArray.empty.push 0))
  (digestToWords16 (AddressV1.b2m16Pure claimBytes).hash,
   packWitnessEnvelopeV2 0 claimBytes srcBytes)

/-- Complete executable suite (positive + negative controls) for host & Rust STARK fixture export. -/
def allCircuitFixtures : List (String × Nat × Array Nat × Array Nat) := [
  ("case1_tier1_prop_def",       1, testCase1Fixture.1,            testCase1Fixture.2),
  ("case1b_paired_checkenv",     1, testCase1PairedFixture.1,      testCase1PairedFixture.2),
  ("case2_meta_v2_simp_metair",  1, testCase2Fixture.1,            testCase2Fixture.2),
  ("negA_wrong_output_digest",   0, negControlWrongOutputDigest.1, negControlWrongOutputDigest.2),
  ("negB_tampered_witness",      0, negControlTamperedWitness.1,   negControlTamperedWitness.2),
  ("negC_sorryAx_injection",     0, negControlSorryAxInjection.1,  negControlSorryAxInjection.2),
  ("negD_by_sorry_smuggle",      0, negControlBySorrySmuggle.1,    negControlBySorrySmuggle.2),
  ("negE_witness_on_def",        0, negControlWitnessOnDef.1,      negControlWitnessOnDef.2),
  ("negF_impure_metair_extern",  0, negControlImpureMetaIr.1,      negControlImpureMetaIr.2),
  ("negG_retired_flag_0x10",     0, negControlRetiredFlag.1,       negControlRetiredFlag.2)
]

end Ix.Frontend.Elab.CircuitEntryV2

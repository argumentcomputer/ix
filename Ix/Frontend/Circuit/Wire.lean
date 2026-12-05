/-
  Ix.Frontend.Circuit.Wire: Pure first-order wire primitives, UTF-8 decoding,
  unified ElabClaim decoding, and O(N) canonical ByteList serializers
  for compiling `Ix.Frontend` to Aiur via `IxCCAiur`.

  Pure hygiene: zero `Ix.Compile.CircuitContract`, zero `Aiur`, zero `Std.HashMap`,
  zero `USize`, zero `partial`/`unsafe`/`sorry`/`axiom`.
-/
module

public import Ix.Frontend.Elab.Command
public import Ix.Address.Pure

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend.Circuit.Wire

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Section 1: Monomorphic Wire ADTs (Matching `IxCCAiur.IxVM.Wire`) -/

/-- Dedicated monomorphic wire byte list (`Bytes::Stream = Lists::List<UInt8::U8>`).
    Kept distinct from `Ix.Frontend.Sym` so polymorphic containers holding `Sym`
    (`Stx`, `FName`, `List Sym`, `Option Sym`) never pollute `Wire.ByteList` to `Obj`! -/
inductive ByteList where
  | nil : ByteList
  | cons (b : Nat) (rest : ByteList) : ByteList
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Force a `Nat` byte to unboxed `Shape.nat` (`Field`) without a divmod lookup,
    preventing `.any`-shaped inputs from polluting `Wire.ByteList.cons`'s head
    field out of zero-copy `Bytes::Stream` lowering (`rewriteByteListProgram`). -/
@[inline] def unboxByte (b : Nat) : Nat :=
  Nat.sub (Nat.add b 1) 1

def wireToSym : ByteList → Sym
  | .nil => .nil
  | .cons b rest => .cons b (wireToSym rest)

def appendSymToWire : Sym → ByteList → ByteList
  | .nil, tail => tail
  | .cons b rest, tail => .cons (unboxByte b) (appendSymToWire rest tail)

/-- 8 little-endian 32-bit words representing a 32-byte BLAKE3 digest. -/
structure DigestWords where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def zeroDigestWords : DigestWords :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

def digestWordsEq (a b : DigestWords) : Bool :=
  Nat.beq a.w0 b.w0 && Nat.beq a.w1 b.w1 && Nat.beq a.w2 b.w2 && Nat.beq a.w3 b.w3 &&
  Nat.beq a.w4 b.w4 && Nat.beq a.w5 b.w5 && Nat.beq a.w6 b.w6 && Nat.beq a.w7 b.w7

structure ParseU8 where
  ok   : Bool
  val  : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

structure ParseU32 where
  ok   : Bool
  val  : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

structure ParseAddrWords where
  ok   : Bool
  addr : DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

structure ParseTagN where
  ok   : Bool
  flag : Nat
  lo32 : Nat
  hi32 : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-! ## Section 2: `IxVMIO`, `Blake3`, and `IxCodec` Intrinsic Boundaries -/

/-- `@[circuit_intrinsic "ixvm.io.read_auth_claim"]`: query channel 0 (`ixvm.io.claim`),
    verify `BLAKE3(stream) == [d0..d7]` on the raw `Bytes::Stream`, and return `ByteList`. -/
def ioReadAuthClaim (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  if Nat.beq d0 0 && Nat.beq d1 0 && Nat.beq d2 0 && Nat.beq d3 0 &&
     Nat.beq d4 0 && Nat.beq d5 0 && Nat.beq d6 0 && Nat.beq d7 0
  then .nil else .cons 4 .nil

/-- `@[circuit_intrinsic "ixvm.io.read_auth_channel"]`: query `ixvm.io.info(channel, key)`,
    verify `BLAKE3(stream) == [w0..w7]` on the raw `Bytes::Stream`, and return `ByteList`. -/
def ioReadAuthChannel9 (channel w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : ByteList :=
  if Nat.beq channel 0 && Nat.beq w0 0 && Nat.beq w1 0 && Nat.beq w2 0 &&
     Nat.beq w3 0 && Nat.beq w4 0 && Nat.beq w5 0 && Nat.beq w6 0 && Nat.beq w7 0
  then .nil else .cons 5 .nil

/-- Thin wrapper unpacking `DigestWords` into 9 flat scalars for `ioReadAuthChannel9`. -/
def ioReadAuthChannel (channel : Nat) (key : DigestWords) : ByteList :=
  ioReadAuthChannel9 channel key.w0 key.w1 key.w2 key.w3 key.w4 key.w5 key.w6 key.w7

/-- `@[circuit_intrinsic "blake3.hash_words"]`: compute 8 LE 32-bit BLAKE3 digest words. -/
def blake3HashWords (bs : ByteList) : DigestWords :=
  match bs with
  | .nil => zeroDigestWords
  | .cons b _ =>
    let m := Nat.mod b 256
    { w0 := m, w1 := m, w2 := m, w3 := m, w4 := m, w5 := m, w6 := m, w7 := m }

/-! ## Section 3: Pure Wire Decoders -/

def parseU8 : ByteList → ParseU8
  | .cons b rest => { ok := true, val := b, rest }
  | .nil         => { ok := false, val := 0, rest := .nil }

def popWordLE : ByteList → ParseU32
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    let w := Nat.add (Nat.mod b0 256) (Nat.add (Nat.mul (Nat.mod b1 256) 256)
      (Nat.add (Nat.mul (Nat.mod b2 256) 65536) (Nat.mul (Nat.mod b3 256) 16777216)))
    { ok := true, val := w, rest }
  | s => { ok := false, val := 0, rest := s }

/-- Consume a 32-byte address into flat `DigestWords` (`@[circuit_intrinsic "ixvm.codec.read_addr32"]`). -/
def parseAddrWords (s : ByteList) : ParseAddrWords :=
  let p0 := popWordLE s
  let p1 := popWordLE p0.rest
  let p2 := popWordLE p1.rest
  let p3 := popWordLE p2.rest
  let p4 := popWordLE p3.rest
  let p5 := popWordLE p4.rest
  let p6 := popWordLE p5.rest
  let p7 := popWordLE p6.rest
  { ok := p7.ok
    addr := { w0 := p0.val, w1 := p1.val, w2 := p2.val, w3 := p3.val,
              w4 := p4.val, w5 := p5.val, w6 := p6.val, w7 := p7.val }
    rest := p7.rest }

/-- Read `k` little-endian bytes (`k ≤ 4`) as a `Nat`. -/
def readBytesLEAux : Nat → Nat → Nat → ByteList → ParseU32
  | 0, acc, _, s => { ok := true, val := acc, rest := s }
  | _ + 1, _, _, .nil => { ok := false, val := 0, rest := .nil }
  | k + 1, acc, mult, .cons b rest =>
    readBytesLEAux k (Nat.add acc (Nat.mul b mult)) (Nat.mul mult 256) rest

/-- Pure `TagN(0)` varint decoder (`@[circuit_intrinsic "ixvm.codec.read_tag0"]`). -/
def parseTagN0 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons hdr rest =>
    if Nat.blt hdr 128 then
      { ok := true, flag := 0, lo32 := hdr, hi32 := 0, rest }
    else if Nat.blt hdr 192 then
      match rest with
      | .cons b0 r1 =>
        let v := Nat.add 128 (Nat.add (Nat.mul (Nat.sub hdr 128) 256) b0)
        { ok := true, flag := 0, lo32 := v, hi32 := 0, rest := r1 }
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
    else if Nat.blt hdr 224 then
      match rest with
      | .cons b0 (.cons b1 r2) =>
        let v := Nat.add 16512 (Nat.add (Nat.mul (Nat.sub hdr 192) 65536)
          (Nat.add (Nat.mul b0 256) b1))
        { ok := true, flag := 0, lo32 := v, hi32 := 0, rest := r2 }
      | _ => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
    else
      { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }

/-- Pure `TagN(4)` header decoder (`@[circuit_intrinsic "ixvm.codec.read_tag4"]`). -/
def parseTagN4 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons hdr rest =>
    let flag := Nat.div hdr 16
    let low := Nat.mod hdr 16
    if Nat.blt low 8 then
      { ok := true, flag, lo32 := low, hi32 := 0, rest }
    else if Nat.blt low 12 then
      match rest with
      | .cons b0 r1 =>
        let v := Nat.add 8 (Nat.add (Nat.mul (Nat.sub low 8) 256) b0)
        { ok := true, flag, lo32 := v, hi32 := 0, rest := r1 }
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
    else
      { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }

def skipAddrs : Nat → ByteList → ParseU8
  | 0, s => { ok := true, val := 0, rest := s }
  | n + 1, s =>
    let p := parseAddrWords s
    match p.ok with
    | false => { ok := false, val := 0, rest := .nil }
    | true  => skipAddrs n p.rest

def isByteListNil : ByteList → Bool
  | .nil => true
  | .cons _ _ => false

/-! ## Section 4: Unified `ElabClaim` (`0xE8 0x0B | 04 03`) Wire Parser -/

/-- Decoded elaboration claim from channel 0 (`0xE8 0x0B | 04 03`). -/
structure ParsedElabClaim where
  ok          : Bool
  kind        : Nat          -- 0 = parseOnly, 1 = alphaEnv, 2 = ixonEnv, 3 = singleConst
  seedPrelude : Bool
  sourceAddr  : DigestWords
  outputAddr  : DigestWords
  hasImports  : Bool
  importsAddr : DigestWords
  hasSyntax   : Bool
  syntaxAddr  : DigestWords
  hasExports  : Bool
  exportsAddr : DigestWords
  deriving BEq, DecidableEq, Repr

def failParsedElabClaim : ParsedElabClaim :=
  { ok := false, kind := 0, seedPrelude := false
    sourceAddr := zeroDigestWords, outputAddr := zeroDigestWords
    hasImports := false, importsAddr := zeroDigestWords
    hasSyntax := false, syntaxAddr := zeroDigestWords
    hasExports := false, exportsAddr := zeroDigestWords }

/-- Decode the unified `Ixon.ElabClaim` (`E8 0B | 04 03 | kind | flags | sourceAddr:32 | outputAddr:32 [optional...]`),
    enforcing exact EOF. -/
def parseElabClaim (s : ByteList) : ParsedElabClaim :=
  let t := parseTagN4 s
  if !t.ok || !Nat.beq t.flag 14 || !Nat.beq t.lo32 19 || !Nat.beq t.hi32 0 then
    failParsedElabClaim
  else
    let pFmt := parseU8 t.rest
    if !pFmt.ok || !Nat.beq pFmt.val 4 then
      failParsedElabClaim
    else
      let pVal := parseU8 pFmt.rest
      if !pVal.ok || !Nat.beq pVal.val 3 then
        failParsedElabClaim
      else
        let pKind := parseU8 pVal.rest
        if !pKind.ok || !Nat.blt pKind.val 4 then failParsedElabClaim
        else
          let pFlags := parseU8 pKind.rest
          if !pFlags.ok || !Nat.blt pFlags.val 16 then failParsedElabClaim
          else
            let flags := pFlags.val
            let seedPrelude := Nat.beq (Nat.mod flags 2) 1
            let hasImports  := Nat.beq (Nat.mod (Nat.div flags 2) 2) 1
            let hasSyntax   := Nat.beq (Nat.mod (Nat.div flags 4) 2) 1
            let hasExports  := Nat.beq (Nat.mod (Nat.div flags 8) 2) 1
            let pSrc := parseAddrWords pFlags.rest
            if !pSrc.ok then failParsedElabClaim
            else
              let pOut := parseAddrWords pSrc.rest
              if !pOut.ok then failParsedElabClaim
              else
                let (ok1, impAddr, r1) :=
                  if hasImports then
                    let p := parseAddrWords pOut.rest
                    (p.ok, p.addr, p.rest)
                  else (true, zeroDigestWords, pOut.rest)
                if !ok1 then failParsedElabClaim
                else
                  let (ok2, stxAddr, r2) :=
                    if hasSyntax then
                      let p := parseAddrWords r1
                      (p.ok, p.addr, p.rest)
                    else (true, zeroDigestWords, r1)
                  if !ok2 then failParsedElabClaim
                  else
                    let (ok3, expAddr, r3) :=
                      if hasExports then
                        let p := parseAddrWords r2
                        (p.ok, p.addr, p.rest)
                      else (true, zeroDigestWords, r2)
                    if !ok3 || !isByteListNil r3 then failParsedElabClaim
                    else
                      { ok := true, kind := pKind.val, seedPrelude
                        sourceAddr := pSrc.addr, outputAddr := pOut.addr
                        hasImports, importsAddr := impAddr
                        hasSyntax, syntaxAddr := stxAddr
                        hasExports, exportsAddr := expAddr }

/-! ## Section 5: Strict Pure UTF-8 Decoder & Encoder (`ByteList ↔ List Char`) -/

/-- Strict UTF-8 decoder from `ByteList` into `Option (List Char)` (structurally recursive). -/
def decodeUtf8Aux : ByteList → List Char → Option (List Char)
  | .nil, revAcc => some revAcc.reverse
  | .cons b0 rest, revAcc =>
    if Nat.blt b0 128 then
      decodeUtf8Aux rest (Char.ofNat b0 :: revAcc)
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match rest with
      | .cons b1 r1 =>
        if Nat.ble 128 b1 && Nat.blt b1 192 then
          let cp := Nat.add (Nat.mul (Nat.sub b0 192) 64) (Nat.sub b1 128)
          decodeUtf8Aux r1 (Char.ofNat cp :: revAcc)
        else none
      | .nil => none
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match rest with
      | .cons b1 (.cons b2 r2) =>
        if Nat.ble 128 b1 && Nat.blt b1 192 && Nat.ble 128 b2 && Nat.blt b2 192 then
          let cp := Nat.add (Nat.mul (Nat.sub b0 224) 4096)
            (Nat.add (Nat.mul (Nat.sub b1 128) 64) (Nat.sub b2 128))
          if Nat.ble 2048 cp && (Nat.blt cp 55296 || Nat.ble 57344 cp) then
            decodeUtf8Aux r2 (Char.ofNat cp :: revAcc)
          else none
        else none
      | _ => none
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match rest with
      | .cons b1 (.cons b2 (.cons b3 r3)) =>
        if Nat.ble 128 b1 && Nat.blt b1 192 &&
           Nat.ble 128 b2 && Nat.blt b2 192 &&
           Nat.ble 128 b3 && Nat.blt b3 192 then
          let cp := Nat.add (Nat.mul (Nat.sub b0 240) 262144)
            (Nat.add (Nat.mul (Nat.sub b1 128) 4096)
              (Nat.add (Nat.mul (Nat.sub b2 128) 64) (Nat.sub b3 128)))
          if Nat.ble 65536 cp && Nat.ble cp 1114111 then
            decodeUtf8Aux r3 (Char.ofNat cp :: revAcc)
          else none
        else none
      | _ => none
    else
      none

def decodeUtf8Bytes (bs : ByteList) : Option (List Char) :=
  decodeUtf8Aux bs []

/-- Encode a single Unicode scalar `Char` as UTF-8 bytes prepended to `tail` (O(1)). -/
def encodeCharUtf8Acc (c : Char) (tail : ByteList) : ByteList :=
  let n := c.val.toNat
  if Nat.blt n 128 then
    .cons (unboxByte n) tail
  else if Nat.blt n 2048 then
    .cons (Nat.add 192 (Nat.div n 64))
      (.cons (Nat.add 128 (Nat.mod n 64)) tail)
  else if Nat.blt n 65536 then
    .cons (Nat.add 224 (Nat.div n 4096))
      (.cons (Nat.add 128 (Nat.mod (Nat.div n 64) 64))
        (.cons (Nat.add 128 (Nat.mod n 64)) tail))
  else
    .cons (Nat.add 240 (Nat.div n 262144))
      (.cons (Nat.add 128 (Nat.mod (Nat.div n 4096) 64))
        (.cons (Nat.add 128 (Nat.mod (Nat.div n 64) 64))
          (.cons (Nat.add 128 (Nat.mod n 64)) tail)))

/-- Encode a `List Char` as UTF-8 bytes prepended to `tail` in O(N). -/
def encodeCharsUtf8Acc : List Char → ByteList → ByteList
  | [], tail => tail
  | c :: cs, tail => encodeCharUtf8Acc c (encodeCharsUtf8Acc cs tail)

/-- Encode a `Nat` using canonical LEB128 base-128 varint (7 bits/byte) prepended to `tail`.
    For all `n : Nat`, `n < 128 ^ (n + 1)` so `encodeVarNatFuel (Nat.add n 1) n tail`
    never truncates and emits the unique shortest canonical LEB128 encoding. -/
def encodeVarNatFuel : Nat → Nat → ByteList → ByteList
  | 0, n, tail => .cons (Nat.mod n 128) tail
  | k + 1, n, tail =>
    if Nat.blt n 128 then
      .cons (unboxByte n) tail
    else
      .cons (Nat.add 128 (Nat.mod n 128)) (encodeVarNatFuel k (Nat.div n 128) tail)

def encodeVarNat (n : Nat) (tail : ByteList) : ByteList :=
  encodeVarNatFuel (Nat.add n 1) n tail

def encodeBool (b : Bool) (tail : ByteList) : ByteList :=
  .cons (if b then 1 else 0) tail

def encodeSymAcc (s : Sym) (tail : ByteList) : ByteList :=
  encodeVarNat (Sym.utf8CharCount s) (appendSymToWire s tail)

def encodeFNameAcc : FName → ByteList → ByteList
  | .anon, tail => .cons 20 tail
  | .str p s, tail => .cons 21 (encodeFNameAcc p (encodeSymAcc s tail))
  | .num p n, tail => .cons 22 (encodeFNameAcc p (encodeVarNat n tail))

/-- Monomorphic result for single-pass UTF-8 char-counting + `ByteList` emission
    (keeps `Wire.ByteList` unpolluted and halves `encodeStringAcc` traversal rows). -/
structure U8EncodeRes where
  count : Nat
  bytes : ByteList

def u8ListEncodeAcc : List UInt8 → ByteList → U8EncodeRes
  | [], tail => { count := 0, bytes := tail }
  | b :: rest, tail =>
    let r := u8ListEncodeAcc rest tail
    let n := unboxByte b.toNat
    let c := if Nat.ble 128 n && Nat.ble n 191 then r.count else Nat.add r.count 1
    { count := c, bytes := .cons n r.bytes }

def encodeStringAcc (s : String) (tail : ByteList) : ByteList :=
  let r := u8ListEncodeAcc s.toByteArray.data.toList tail
  encodeVarNat r.count r.bytes

def encodeNameAcc : Ix.Name → ByteList → ByteList
  | .anonymous _, tail => .cons 20 tail
  | .str p s _, tail => .cons 21 (encodeNameAcc p (encodeStringAcc s tail))
  | .num p n _, tail => .cons 22 (encodeNameAcc p (encodeVarNat n tail))

def encodeNamesListAcc : List Ix.Name → ByteList → ByteList
  | [], tail => tail
  | n :: ns, tail => encodeNameAcc n (encodeNamesListAcc ns tail)

def encodeNamesAcc (ns : Array Ix.Name) (tail : ByteList) : ByteList :=
  let xs := ns.toList
  encodeVarNat xs.length (encodeNamesListAcc xs tail)

/-! ## Section 6: Canonical `Stx` Serializer (`syntaxAddr`) -/

def encodeSyntaxAcc : Stx → ByteList → ByteList
  | .missing, tail => .cons 0 tail
  | .atom _ val, tail => .cons 1 (encodeSymAcc val tail)
  | .ident _ _ val, tail => .cons 2 (encodeFNameAcc val tail)
  | .node _ kind args, tail =>
    .cons 3 (encodeFNameAcc kind (encodeVarNat args.size (encodeSyntaxAcc args tail)))
  | .snil, tail => tail
  | .scons h t, tail => encodeSyntaxAcc h (encodeSyntaxAcc t tail)

def hashSyntaxWords (stx : Stx) : DigestWords :=
  blake3HashWords (encodeSyntaxAcc stx .nil)

/-! ## Section 6b: Canonical `Stx` Decoder (`verifyElabStx` compositional entrypoint) -/

/-- Distinct field order (`val, ok, rest`) from `ParseU8`/`ParseU32` (`ok, val, rest`)
    so Ixon assigns it a distinct content address and `decodeVarNatLoop`'s recursive
    `mult * 128` `BigNat` upgrade never propagates into `ParseU32` / `DigestWords`. -/
structure ParseNatRes where
  val  : Nat
  ok   : Bool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Structurally recursive canonical LEB128 decoder over `ByteList`:
    supports arbitrary-precision `Nat` (zero off-by-one byte cap), rejects non-byte
    values (`≥ 256`), and strictly rejects non-canonical overlong encodings with a
    trailing `0x00` continuation byte (e.g. `[0x80, 0x00]`). -/
def decodeVarNatLoop (acc mult : Nat) (isFirst : Bool) : ByteList → ParseNatRes
  | .nil => { ok := false, val := 0, rest := .nil }
  | .cons b rest =>
    if !Nat.blt b 256 then
      { ok := false, val := 0, rest := .nil }
    else if Nat.blt b 128 then
      if !isFirst && Nat.beq b 0 then
        { ok := false, val := 0, rest := .nil }
      else
        { ok := true, val := Nat.add acc (Nat.mul b mult), rest }
    else
      let lo := Nat.sub b 128
      decodeVarNatLoop (Nat.add acc (Nat.mul lo mult)) (Nat.mul mult 128) false rest

def decodeVarNat (s : ByteList) : ParseNatRes :=
  decodeVarNatLoop 0 1 true s

structure ParseSymRes where
  ok   : Bool
  val  : Sym
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Decode `n` strict RFC 3629 UTF-8 Unicode scalars from `ByteList` into `Sym`.
    Rejects stray continuation bytes, overlong encodings (`0xC0..0xC1`, `0xE0 0x80..0x9F`,
    `0xF0 0x80..0x8F`), UTF-16 surrogates (`0xED 0xA0..0xBF`), codepoints `> U+10FFFF`
    (`0xF4 0x90..0xBF`, `0xF5..0xFF`), and non-byte values (`≥ 256`). -/
def decodeSymCharsRev : Nat → ByteList → Sym → ParseSymRes
  | 0, s, revAcc => { ok := true, val := Sym.reverse revAcc, rest := s }
  | n + 1, .cons b0 rest0, revAcc =>
    if Nat.blt b0 128 then
      decodeSymCharsRev n rest0 (.cons b0 revAcc)
    else if Nat.ble 194 b0 && Nat.ble b0 223 then
      match rest0 with
      | .cons b1 rest1 =>
        if Nat.ble 128 b1 && Nat.ble b1 191 then
          decodeSymCharsRev n rest1 (.cons b1 (.cons b0 revAcc))
        else { ok := false, val := .nil, rest := .nil }
      | .nil => { ok := false, val := .nil, rest := .nil }
    else if Nat.ble 224 b0 && Nat.ble b0 239 then
      match rest0 with
      | .cons b1 (.cons b2 rest2) =>
        let ok1 :=
          if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
          else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 then
          decodeSymCharsRev n rest2 (.cons b2 (.cons b1 (.cons b0 revAcc)))
        else { ok := false, val := .nil, rest := .nil }
      | _ => { ok := false, val := .nil, rest := .nil }
    else if Nat.ble 240 b0 && Nat.ble b0 244 then
      match rest0 with
      | .cons b1 (.cons b2 (.cons b3 rest3)) =>
        let ok1 :=
          if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
          else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
          else Nat.ble 128 b1 && Nat.ble b1 191
        if ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
           Nat.ble 128 b3 && Nat.ble b3 191 then
          decodeSymCharsRev n rest3 (.cons b3 (.cons b2 (.cons b1 (.cons b0 revAcc))))
        else { ok := false, val := .nil, rest := .nil }
      | _ => { ok := false, val := .nil, rest := .nil }
    else
      { ok := false, val := .nil, rest := .nil }
  | _ + 1, .nil, _ => { ok := false, val := .nil, rest := .nil }

def decodeSym (s : ByteList) : ParseSymRes :=
  let lenRes := decodeVarNat s
  if !lenRes.ok then { ok := false, val := .nil, rest := lenRes.rest }
  else decodeSymCharsRev lenRes.val lenRes.rest .nil

structure ParseFNameRes where
  ok   : Bool
  val  : FName
  rest : ByteList

def decodeFNameFuel : Nat → ByteList → ParseFNameRes
  | 0, s => { ok := false, val := .anon, rest := s }
  | k + 1, .cons tag rest =>
    if Nat.beq tag 20 then
      { ok := true, val := .anon, rest }
    else if Nat.beq tag 21 then
      let pRes := decodeFNameFuel k rest
      if !pRes.ok then { ok := false, val := .anon, rest := pRes.rest }
      else
        let sRes := decodeSym pRes.rest
        if !sRes.ok then { ok := false, val := .anon, rest := sRes.rest }
        else { ok := true, val := .str pRes.val sRes.val, rest := sRes.rest }
    else if Nat.beq tag 22 then
      let pRes := decodeFNameFuel k rest
      if !pRes.ok then { ok := false, val := .anon, rest := pRes.rest }
      else
        let nRes := decodeVarNat pRes.rest
        if !nRes.ok then { ok := false, val := .anon, rest := nRes.rest }
        else { ok := true, val := .num pRes.val nRes.val, rest := nRes.rest }
    else
      { ok := false, val := .anon, rest }
  | _ + 1, .nil => { ok := false, val := .anon, rest := .nil }

structure ParseStxRes where
  ok   : Bool
  val  : Stx
  rest : ByteList

mutual
def decodeSyntaxFuel : Nat → ByteList → ParseStxRes
  | 0, s => { ok := false, val := .missing, rest := s }
  | k + 1, .cons tag rest =>
    if Nat.beq tag 0 then
      { ok := true, val := .missing, rest }
    else if Nat.beq tag 1 then
      let sRes := decodeSym rest
      if !sRes.ok then { ok := false, val := .missing, rest := sRes.rest }
      else { ok := true, val := .atom .none sRes.val, rest := sRes.rest }
    else if Nat.beq tag 2 then
      let nRes := decodeFNameFuel 64 rest
      if !nRes.ok then { ok := false, val := .missing, rest := nRes.rest }
      else { ok := true, val := .ident .none .nil nRes.val, rest := nRes.rest }
    else if Nat.beq tag 3 then
      let kRes := decodeFNameFuel 64 rest
      if !kRes.ok then { ok := false, val := .missing, rest := kRes.rest }
      else
        let nRes := decodeVarNat kRes.rest
        if !nRes.ok then { ok := false, val := .missing, rest := nRes.rest }
        else
          let aRes := decodeSyntaxListFuel k nRes.val nRes.rest
          if !aRes.ok then { ok := false, val := .missing, rest := aRes.rest }
          else { ok := true, val := .node .none kRes.val aRes.val, rest := aRes.rest }
    else
      { ok := false, val := .missing, rest }
  | _ + 1, .nil => { ok := false, val := .missing, rest := .nil }

def decodeSyntaxListFuel : Nat → Nat → ByteList → ParseStxRes
  | _, 0, s => { ok := true, val := .snil, rest := s }
  | 0, _ + 1, s => { ok := false, val := .snil, rest := s }
  | k + 1, n + 1, s =>
    let hRes := decodeSyntaxFuel k s
    if !hRes.ok then { ok := false, val := .snil, rest := hRes.rest }
    else
      let tRes := decodeSyntaxListFuel k n hRes.rest
      if !tRes.ok then { ok := false, val := .snil, rest := tRes.rest }
      else { ok := true, val := .scons hRes.val tRes.val, rest := tRes.rest }
end

def decodeSyntax (s : ByteList) : Option Stx :=
  let res := decodeSyntaxFuel 4096 s
  if res.ok && isByteListNil res.rest then some res.val else none

/-! ## Section 7: Lossless Alpha-Canonical `IxElabEnv` Serializer (`outputAddr`)

Matches `FrontendWire.ofEnv` from `ap/frontend-aiur-benchmark`: commits to every
elaborated constant's full kernel payload (levels, exprs, metadata, binder infos,
flags, recursor rules), omitting only alpha-irrelevant binder names and cached
intermediate hashes, sorted canonically by constant name. -/

def encodeLevelAcc : Ix.Level → ByteList → ByteList
  | .zero _, tail => .cons 0 tail
  | .succ u _, tail => .cons 1 (encodeLevelAcc u tail)
  | .max u v _, tail => .cons 2 (encodeLevelAcc u (encodeLevelAcc v tail))
  | .imax u v _, tail => .cons 3 (encodeLevelAcc u (encodeLevelAcc v tail))
  | .param n _, tail => .cons 4 (encodeNameAcc n tail)
  | .mvar n _, tail => .cons 5 (encodeNameAcc n tail)

def encodeLevelsListAcc : List Ix.Level → ByteList → ByteList
  | [], tail => tail
  | u :: us, tail => encodeLevelAcc u (encodeLevelsListAcc us tail)

def encodeLevelsAcc (us : Array Ix.Level) (tail : ByteList) : ByteList :=
  let xs := us.toList
  encodeVarNat xs.length (encodeLevelsListAcc xs tail)

def encodeIxSubstringAcc (sub : Ix.Substring) (tail : ByteList) : ByteList :=
  encodeStringAcc sub.str (encodeVarNat sub.startPos (encodeVarNat sub.stopPos tail))

def encodeIxSourceInfoAcc : Ix.SourceInfo → ByteList → ByteList
  | .none, tail => .cons 0 tail
  | .original leading leadingPos trailing trailingPos, tail =>
    .cons 1 (encodeIxSubstringAcc leading (encodeVarNat leadingPos
      (encodeIxSubstringAcc trailing (encodeVarNat trailingPos tail))))
  | .synthetic start stop canonical, tail =>
    .cons 2 (encodeVarNat start (encodeVarNat stop (encodeBool canonical tail)))

def encodeStringsListAcc : List String → ByteList → ByteList
  | [], tail => tail
  | s :: ss, tail => encodeStringAcc s (encodeStringsListAcc ss tail)

def encodeIxPreresolvedAcc : Ix.SyntaxPreresolved → ByteList → ByteList
  | .namespace nm, tail => .cons 0 (encodeNameAcc nm tail)
  | .decl nm aliases, tail =>
    let xs := aliases.toList
    .cons 1 (encodeNameAcc nm (encodeVarNat xs.length (encodeStringsListAcc xs tail)))

def encodeIxPreresolvedListAcc : List Ix.SyntaxPreresolved → ByteList → ByteList
  | [], tail => tail
  | p :: ps, tail => encodeIxPreresolvedAcc p (encodeIxPreresolvedListAcc ps tail)

mutual
def encodeIxSyntaxAcc : Ix.Syntax → ByteList → ByteList
  | .missing, tail => .cons 0 tail
  | .node info kind ⟨xs⟩, tail =>
    .cons 1 (encodeIxSourceInfoAcc info (encodeNameAcc kind
      (encodeVarNat xs.length (encodeIxSyntaxListAcc xs tail))))
  | .atom info val, tail =>
    .cons 2 (encodeIxSourceInfoAcc info (encodeStringAcc val tail))
  | .ident info rawVal val pre, tail =>
    let ps := pre.toList
    .cons 3 (encodeIxSourceInfoAcc info (encodeIxSubstringAcc rawVal
      (encodeNameAcc val (encodeVarNat ps.length (encodeIxPreresolvedListAcc ps tail)))))

def encodeIxSyntaxListAcc : List Ix.Syntax → ByteList → ByteList
  | [], tail => tail
  | s :: ss, tail => encodeIxSyntaxAcc s (encodeIxSyntaxListAcc ss tail)
end

def encodeDataValueAcc : Ix.DataValue → ByteList → ByteList
  | .ofString s, tail => .cons 0 (encodeStringAcc s tail)
  | .ofBool b, tail => .cons 1 (encodeBool b tail)
  | .ofName n, tail => .cons 2 (encodeNameAcc n tail)
  | .ofNat n, tail => .cons 3 (encodeVarNat n tail)
  | .ofInt i, tail =>
    match i with
    | .ofNat n => .cons 4 (.cons 0 (encodeVarNat n tail))
    | .negSucc n => .cons 4 (.cons 1 (encodeVarNat n tail))
  | .ofSyntax s, tail => .cons 5 (encodeIxSyntaxAcc s tail)

def encodeMDataListAcc : List (Ix.Name × Ix.DataValue) → ByteList → ByteList
  | [], tail => tail
  | (n, v) :: rest, tail => encodeNameAcc n (encodeDataValueAcc v (encodeMDataListAcc rest tail))

def encodeBinderInfoTag (bi : Lean.BinderInfo) : Nat :=
  match bi with
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

def encodeExprAcc : Ix.Expr → ByteList → ByteList
  | .bvar i _, tail => .cons 0 (encodeVarNat i tail)
  | .sort u _, tail => .cons 1 (encodeLevelAcc u tail)
  | .const n us _, tail => .cons 2 (encodeNameAcc n (encodeLevelsAcc us tail))
  | .app f a _, tail => .cons 3 (encodeExprAcc f (encodeExprAcc a tail))
  | .lam _ a b bi _, tail =>
    .cons 4 (.cons (encodeBinderInfoTag bi) (encodeExprAcc a (encodeExprAcc b tail)))
  | .forallE _ a b bi _, tail =>
    .cons 5 (.cons (encodeBinderInfoTag bi) (encodeExprAcc a (encodeExprAcc b tail)))
  | .letE _ t v b nd _, tail =>
    .cons 6 (encodeBool nd (encodeExprAcc t (encodeExprAcc v (encodeExprAcc b tail))))
  | .lit (.natVal n) _, tail => .cons 7 (encodeVarNat n tail)
  | .lit (.strVal s) _, tail => .cons 8 (encodeStringAcc s tail)
  | .mdata d e _, tail =>
    let xs := d.toList
    .cons 9 (encodeVarNat xs.length (encodeMDataListAcc xs (encodeExprAcc e tail)))
  | .proj n i e _, tail => .cons 10 (encodeNameAcc n (encodeVarNat i (encodeExprAcc e tail)))
  | .fvar n _, tail => .cons 11 (encodeNameAcc n tail)
  | .mvar n _, tail => .cons 12 (encodeNameAcc n tail)

def encodeHintsAcc : Lean.ReducibilityHints → ByteList → ByteList
  | .opaque, tail => .cons 0 tail
  | .abbrev, tail => .cons 1 tail
  | .regular n, tail => .cons 2 (encodeVarNat n.toNat tail)

def encodeSafetyByte : Lean.DefinitionSafety → Nat
  | .safe => 0
  | .unsafe => 1
  | .partial => 2

def encodeRulesListAcc : List Ix.RecursorRule → ByteList → ByteList
  | [], tail => tail
  | r :: rs, tail =>
    encodeNameAcc r.ctor (encodeVarNat r.nfields (encodeExprAcc r.rhs (encodeRulesListAcc rs tail)))

def encodeRulesAcc (rs : Array Ix.RecursorRule) (tail : ByteList) : ByteList :=
  let xs := rs.toList
  encodeVarNat xs.length (encodeRulesListAcc xs tail)

def encodeConstValAcc (c : Ix.ConstantVal) (tail : ByteList) : ByteList :=
  encodeNameAcc c.name (encodeNamesAcc c.levelParams (encodeExprAcc c.type tail))

def encodeConstantAcc (ci : Ix.ConstantInfo) (tail : ByteList) : ByteList :=
  match ci with
  | .axiomInfo v =>
    .cons 100 (encodeConstValAcc v.cnst (encodeBool v.isUnsafe tail))
  | .defnInfo v =>
    .cons 101 (encodeConstValAcc v.cnst (encodeExprAcc v.value
      (encodeHintsAcc v.hints (.cons (encodeSafetyByte v.safety) (encodeNamesAcc v.all tail)))))
  | .thmInfo v =>
    .cons 102 (encodeConstValAcc v.cnst (encodeExprAcc v.value (encodeNamesAcc v.all tail)))
  | .opaqueInfo v =>
    .cons 103 (encodeConstValAcc v.cnst (encodeExprAcc v.value
      (encodeBool v.isUnsafe (encodeNamesAcc v.all tail))))
  | .quotInfo v =>
    let kTag := match v.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
    .cons 104 (encodeConstValAcc v.cnst (.cons kTag tail))
  | .inductInfo v =>
    .cons 105 (encodeConstValAcc v.cnst
      (encodeVarNat v.numParams (encodeVarNat v.numIndices
        (encodeNamesAcc v.all (encodeNamesAcc v.ctors (encodeVarNat v.numNested
          (encodeBool v.isRec (encodeBool v.isUnsafe (encodeBool v.isReflexive tail)))))))))
  | .ctorInfo v =>
    .cons 106 (encodeConstValAcc v.cnst
      (encodeNameAcc v.induct (encodeVarNat v.cidx (encodeVarNat v.numParams
        (encodeVarNat v.numFields (encodeBool v.isUnsafe tail))))))
  | .recInfo v =>
    .cons 107 (encodeConstValAcc v.cnst
      (encodeNamesAcc v.all (encodeVarNat v.numParams (encodeVarNat v.numIndices
        (encodeVarNat v.numMotives (encodeVarNat v.numMinors
          (encodeRulesAcc v.rules (encodeBool v.k (encodeBool v.isUnsafe tail)))))))))

def encodeConstListAcc : List Ix.ConstantInfo → ByteList → ByteList
  | [], tail => tail
  | ci :: rest, tail => encodeConstantAcc ci (encodeConstListAcc rest tail)

/-- Extract constants from `IxElabEnv.consts` in sorted `NameMap` order (O(N), zero re-sorting!). -/
def nameMapToListAcc {α : Type} : NameMap α → List (Ix.Name × α) → List (Ix.Name × α)
  | .leaf, acc => acc
  | .node _ k v l r, acc => nameMapToListAcc l ((k, v) :: nameMapToListAcc r acc)

def envSortedConsts (env : IxElabEnv) : List Ix.ConstantInfo :=
  (nameMapToListAcc env.consts []).map (·.2)

/-- Serialize all elaborated constants in deterministic `NameMap` order into a `ByteList`. -/
def encodeAlphaEnv (env : IxElabEnv) : ByteList :=
  let cs := envSortedConsts env
  .cons 0x41 (encodeVarNat cs.length (encodeConstListAcc cs .nil))

def hashAlphaEnvWords (env : IxElabEnv) : DigestWords :=
  blake3HashWords (encodeAlphaEnv env)

/-- Serialize sorted `(Name, blake3(alphaConst))` export table for `exportsAddr`. -/
def encodeWordLE32 (w : Nat) (tail : ByteList) : ByteList :=
  .cons (Nat.mod w 256)
    (.cons (Nat.mod (Nat.div w 256) 256)
      (.cons (Nat.mod (Nat.div w 65536) 256)
        (.cons (Nat.mod (Nat.div w 16777216) 256) tail)))

def encodeDigestWordsAcc (d : DigestWords) (tail : ByteList) : ByteList :=
  encodeWordLE32 d.w0 (encodeWordLE32 d.w1 (encodeWordLE32 d.w2 (encodeWordLE32 d.w3
    (encodeWordLE32 d.w4 (encodeWordLE32 d.w5 (encodeWordLE32 d.w6 (encodeWordLE32 d.w7 tail)))))))

def encodeExportsListWithAcc (hashWords : ByteList → DigestWords) :
    List (Ix.Name × Ix.ConstantInfo) → ByteList → ByteList
  | [], tail => tail
  | (nm, ci) :: rest, tail =>
    let cDig := hashWords (encodeConstantAcc ci .nil)
    encodeNameAcc nm (encodeDigestWordsAcc cDig (encodeExportsListWithAcc hashWords rest tail))

def encodeExportsWith (hashWords : ByteList → DigestWords) (env : IxElabEnv) : ByteList :=
  let entries := nameMapToListAcc env.consts []
  .cons 0x45 (encodeVarNat entries.length (encodeExportsListWithAcc hashWords entries .nil))

def encodeExportsListAcc (entries : List (Ix.Name × Ix.ConstantInfo)) (tail : ByteList) : ByteList :=
  encodeExportsListWithAcc blake3HashWords entries tail

def hashExportsWords (env : IxElabEnv) : DigestWords :=
  blake3HashWords (encodeExportsWith blake3HashWords env)

/-! ## Section 8: Host-Side Helpers (ByteArray ↔ ByteList & Address ↔ DigestWords) -/

def byteListOfByteArray (ba : ByteArray) : ByteList :=
  ba.data.toList.foldr (fun b acc => .cons b.toNat acc) .nil

def byteListToByteArray (bs : ByteList) : ByteArray :=
  let rec go : ByteList → List UInt8 → List UInt8
    | .nil, rev => rev.reverse
    | .cons b rest, rev => go rest (UInt8.ofNat b :: rev)
  ⟨Array.mk (go bs [])⟩

def digestWordsOfAddress (a : Address) : DigestWords :=
  let rd (i : Nat) : Nat :=
    let b0 := (a.hash.data.getD (4 * i) 0).toNat
    let b1 := (a.hash.data.getD (4 * i + 1) 0).toNat
    let b2 := (a.hash.data.getD (4 * i + 2) 0).toNat
    let b3 := (a.hash.data.getD (4 * i + 3) 0).toNat
    b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
  { w0 := rd 0, w1 := rd 1, w2 := rd 2, w3 := rd 3
    w4 := rd 4, w5 := rd 5, w6 := rd 6, w7 := rd 7 }

def hashByteListHost (bs : ByteList) : Address :=
  Address.blake3Pure (byteListToByteArray bs)

def hashSyntaxHost (stx : Stx) : Address :=
  hashByteListHost (encodeSyntaxAcc stx .nil)

def hashAlphaEnvHost (env : IxElabEnv) : Address :=
  hashByteListHost (encodeAlphaEnv env)

def hashExportsHost (env : IxElabEnv) : Address :=
  hashByteListHost (encodeExportsWith (fun bs => digestWordsOfAddress (hashByteListHost bs)) env)

/-! ## Section 9: Wire Injectivity & Canonicality Proofs (`E3`) -/

theorem unboxByte_eq (b : Nat) : unboxByte b = b :=
  Nat.add_sub_cancel b 1

theorem lt_pow_128_succ : ∀ n : Nat, n < 128 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := lt_pow_128_succ n
    have hpow : 128 ^ (n + 2) = 128 ^ (n + 1) * 128 := Nat.pow_succ 128 (n + 1)
    omega

theorem encodeVarNatFuel_agree :
    ∀ (k₁ k₂ n : Nat) (tail : ByteList),
      n < 128 ^ k₁ → n < 128 ^ k₂ →
      encodeVarNatFuel k₁ n tail = encodeVarNatFuel k₂ n tail
  | 0, 0, _, _, _, _ => rfl
  | 0, k₂ + 1, n, tail, h₁, _ => by
    have hn : n = 0 := by simpa using h₁
    subst hn
    simp [encodeVarNatFuel, unboxByte_eq]
  | k₁ + 1, 0, n, tail, _, h₂ => by
    have hn : n = 0 := by simpa using h₂
    subst hn
    simp [encodeVarNatFuel, unboxByte_eq]
  | k₁ + 1, k₂ + 1, n, tail, h₁, h₂ => by
    unfold encodeVarNatFuel
    by_cases hlt : n < 128
    · have hb : Nat.blt n 128 = true := Nat.blt_eq.mpr hlt
      simp [hb]
    · have hb : Nat.blt n 128 = false := by
        cases h : Nat.blt n 128
        · rfl
        · exact False.elim (hlt (Nat.blt_eq.mp h))
      have hdiv₁ : n / 128 < 128 ^ k₁ := by
        rw [Nat.pow_succ] at h₁
        exact Nat.div_lt_of_lt_mul (by omega)
      have hdiv₂ : n / 128 < 128 ^ k₂ := by
        rw [Nat.pow_succ] at h₂
        exact Nat.div_lt_of_lt_mul (by omega)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact encodeVarNatFuel_agree k₁ k₂ (n / 128) tail hdiv₁ hdiv₂

theorem encodeVarNat_lt {n : Nat} (tail : ByteList) (h : n < 128) :
    encodeVarNat n tail = .cons n tail := by
  unfold encodeVarNat
  change encodeVarNatFuel (n + 1) n tail = .cons n tail
  unfold encodeVarNatFuel
  have hb : Nat.blt n 128 = true := Nat.blt_eq.mpr h
  simp [hb, unboxByte_eq]

theorem encodeVarNat_ge {n : Nat} (tail : ByteList) (h : 128 ≤ n) :
    encodeVarNat n tail = .cons (128 + n % 128) (encodeVarNat (n / 128) tail) := by
  unfold encodeVarNat
  change encodeVarNatFuel (n + 1) n tail =
    .cons (128 + n % 128) (encodeVarNatFuel (n / 128 + 1) (n / 128) tail)
  unfold encodeVarNatFuel
  have hb : Nat.blt n 128 = false := by
    cases hblt : Nat.blt n 128
    · rfl
    · have := Nat.blt_eq.mp hblt; omega
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have h1 : n / 128 < 128 ^ n := by
    have hlt := lt_pow_128_succ n
    rw [Nat.pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul (by omega)
  have h2 : n / 128 < 128 ^ (n / 128 + 1) := lt_pow_128_succ (n / 128)
  congr 1
  exact encodeVarNatFuel_agree n (n / 128 + 1) (n / 128) tail h1 h2

theorem encodeVarNat_inj_prefix (n₁ : Nat) :
    ∀ (n₂ : Nat) (t₁ t₂ : ByteList),
      encodeVarNat n₁ t₁ = encodeVarNat n₂ t₂ → n₁ = n₂ ∧ t₁ = t₂ := by
  induction n₁ using Nat.strongRecOn with
  | ind n₁ ih =>
    intro n₂ t₁ t₂ heq
    by_cases h₁ : n₁ < 128
    · by_cases h₂ : n₂ < 128
      · rw [encodeVarNat_lt t₁ h₁, encodeVarNat_lt t₂ h₂] at heq
        cases heq
        exact ⟨rfl, rfl⟩
      · have hge₂ : 128 ≤ n₂ := by omega
        rw [encodeVarNat_lt t₁ h₁, encodeVarNat_ge t₂ hge₂] at heq
        injection heq with hb _
        omega
    · have hge₁ : 128 ≤ n₁ := by omega
      by_cases h₂ : n₂ < 128
      · rw [encodeVarNat_ge t₁ hge₁, encodeVarNat_lt t₂ h₂] at heq
        injection heq with hb _
        omega
      · have hge₂ : 128 ≤ n₂ := by omega
        rw [encodeVarNat_ge t₁ hge₁, encodeVarNat_ge t₂ hge₂] at heq
        injection heq with hb hrest
        have hlt : n₁ / 128 < n₁ := by omega
        obtain ⟨hd, ht⟩ := ih (n₁ / 128) hlt (n₂ / 128) t₁ t₂ hrest
        exact ⟨by omega, ht⟩

theorem encodeVarNat_injective : Function.Injective (fun n => encodeVarNat n .nil) := by
  intro n₁ n₂ h
  exact (encodeVarNat_inj_prefix n₁ n₂ .nil .nil h).1

theorem decodeVarNatLoop_encodeVarNat (n : Nat) :
    ∀ (acc mult : Nat) (isFirst : Bool) (tail : ByteList),
      (isFirst = true ∨ 0 < n) →
      decodeVarNatLoop acc mult isFirst (encodeVarNat n tail) =
        { ok := true, val := acc + n * mult, rest := tail } := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc mult isFirst tail hne
    by_cases hlt : n < 128
    · rw [encodeVarNat_lt tail hlt]
      unfold decodeVarNatLoop
      have h256 : Nat.blt n 256 = true := Nat.blt_eq.mpr (by omega)
      have h128 : Nat.blt n 128 = true := Nat.blt_eq.mpr hlt
      have hzero : ((!isFirst) && Nat.beq n 0) = false := by
        cases isFirst
        · rcases hne with hc | hpos
          · cases hc
          · have hbeq : Nat.beq n 0 = false := by
              cases hb : Nat.beq n 0
              · rfl
              · have := Nat.eq_of_beq_eq_true hb; omega
            simp [hbeq]
        · rfl
      simp [h256, h128, hzero]
    · have hge : 128 ≤ n := by omega
      rw [encodeVarNat_ge tail hge]
      unfold decodeVarNatLoop
      have hb256 : Nat.blt (128 + n % 128) 256 = true := Nat.blt_eq.mpr (by omega)
      have hb128 : Nat.blt (128 + n % 128) 128 = false := by
        cases h : Nat.blt (128 + n % 128) 128
        · rfl
        · have := Nat.blt_eq.mp h; omega
      simp only [hb256, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb128]
      have hsub : Nat.sub (128 + n % 128) 128 = n % 128 := Nat.add_sub_cancel_left 128 (n % 128)
      rw [hsub]
      have hdiv_lt : n / 128 < n := by omega
      have hdiv_pos : 0 < n / 128 := by omega
      have hrec := ih (n / 128) hdiv_lt (Nat.add acc (Nat.mul (n % 128) mult))
        (Nat.mul mult 128) false tail (Or.inr hdiv_pos)
      rw [hrec]
      have hval : Nat.add acc (Nat.mul (n % 128) mult) + n / 128 * Nat.mul mult 128 =
          acc + n * mult := by
        have hdm : 128 * (n / 128) + n % 128 = n := Nat.div_add_mod n 128
        change acc + n % 128 * mult + n / 128 * (mult * 128) = acc + n * mult
        rw [Nat.add_assoc, Nat.mul_comm mult 128, ← Nat.mul_assoc,
            Nat.mul_comm (n / 128) 128, ← Nat.add_mul, Nat.add_comm (n % 128), hdm]
      rw [hval]

theorem decodeVarNat_encodeVarNat (n : Nat) (tail : ByteList) :
    decodeVarNat (encodeVarNat n tail) = { ok := true, val := n, rest := tail } := by
  unfold decodeVarNat
  have h := decodeVarNatLoop_encodeVarNat n 0 1 true tail (Or.inl rfl)
  simpa using h

theorem decodeVarNatLoop_canonical :
    ∀ (s : ByteList) (acc mult : Nat) (isFirst : Bool) (n : Nat) (rest : ByteList),
      decodeVarNatLoop acc mult isFirst s = { ok := true, val := n, rest := rest } →
      ∃ v : Nat, n = acc + v * mult ∧ (isFirst = true ∨ 0 < v) ∧ s = encodeVarNat v rest
  | .nil, acc, mult, isFirst, n, rest, h => by
    unfold decodeVarNatLoop at h
    cases h
  | .cons b s', acc, mult, isFirst, n, rest, h => by
    unfold decodeVarNatLoop at h
    by_cases h256 : b < 256
    · have hb256 : Nat.blt b 256 = true := Nat.blt_eq.mpr h256
      simp only [hb256, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h128 : b < 128
      · have hb128 : Nat.blt b 128 = true := Nat.blt_eq.mpr h128
        simp only [hb128, ↓reduceIte] at h
        cases hbad : ((!isFirst) && Nat.beq b 0)
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hval _ hrest
          have hne : isFirst = true ∨ 0 < b := by
            cases isFirst
            · right
              by_cases hb0 : b = 0
              · subst hb0; simp at hbad
              · omega
            · exact Or.inl rfl
          refine ⟨b, hval.symm, hne, ?_⟩
          rw [hrest, encodeVarNat_lt rest h128]
        · simp [hbad] at h
      · have hb128 : Nat.blt b 128 = false := by
          cases hb : Nat.blt b 128
          · rfl
          · have := Nat.blt_eq.mp hb; omega
        simp only [hb128, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v', hn', hv'ne, hs'⟩ :=
          decodeVarNatLoop_canonical s' (Nat.add acc (Nat.mul (Nat.sub b 128) mult))
            (Nat.mul mult 128) false n rest h
        have hv'pos : 0 < v' := by
          rcases hv'ne with hc | hp
          · cases hc
          · exact hp
        let v := (b - 128) + 128 * v'
        have hv_ge : 128 ≤ v := by omega
        have hv_mod : v % 128 = b - 128 := by omega
        have hv_div : v / 128 = v' := by omega
        refine ⟨v, ?_, Or.inr (by omega), ?_⟩
        · rw [hn']
          change acc + (b - 128) * mult + v' * (mult * 128) = acc + ((b - 128) + 128 * v') * mult
          rw [Nat.add_assoc, Nat.mul_comm mult 128, ← Nat.mul_assoc,
              Nat.mul_comm v' 128, ← Nat.add_mul]
        · rw [encodeVarNat_ge rest hv_ge, hv_mod, hv_div, ← hs']
          have hb_eq : 128 + (b - 128) = b := by omega
          rw [hb_eq]
    · have hb256 : Nat.blt b 256 = false := by
        cases hb : Nat.blt b 256
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      simp [hb256] at h

theorem decodeVarNat_canonical {s : ByteList} {n : Nat} {rest : ByteList}
    (h : decodeVarNat s = { ok := true, val := n, rest := rest }) :
    s = encodeVarNat n rest := by
  obtain ⟨v, hv, _, hs⟩ := decodeVarNatLoop_canonical s 0 1 true n rest h
  have hvn : v = n := by omega
  subst hvn
  exact hs

theorem encodeBool_inj_prefix (b₁ b₂ : Bool) (t₁ t₂ : ByteList)
    (h : encodeBool b₁ t₁ = encodeBool b₂ t₂) : b₁ = b₂ ∧ t₁ = t₂ := by
  cases b₁ <;> cases b₂ <;> simp [encodeBool] at h <;> exact ⟨rfl, h⟩

theorem utf8CharCountAcc_add : ∀ (s : Sym) (k : Nat),
    Sym.utf8CharCountAcc s k = Sym.utf8CharCountAcc s 0 + k
  | .nil, k => by simp [Sym.utf8CharCountAcc]
  | .cons b rest, k => by
    unfold Sym.utf8CharCountAcc
    split
    · exact utf8CharCountAcc_add rest k
    · rw [utf8CharCountAcc_add rest (Nat.add k 1), utf8CharCountAcc_add rest 1]
      simp only [Nat.add_eq]
      omega

theorem reverseAcc_eq_prependRev : ∀ (s acc : Sym),
    Sym.reverseAcc s acc = Sym.prependRev s acc
  | .nil, _ => rfl
  | .cons _ rest, _ => reverseAcc_eq_prependRev rest _

theorem decodeSymCharsRev_appendSymToWire_go (len : Nat) :
    ∀ (s : Sym) (tail : ByteList) (acc : Sym),
      Sym.length s ≤ len →
      Sym.validateUtf8 s = true →
      decodeSymCharsRev (Sym.utf8CharCount s) (appendSymToWire s tail) acc =
        { ok := true, val := Sym.prependRev acc s, rest := tail } := by
  induction len with
  | zero =>
    intro s tail acc hlen _
    cases s with
    | nil =>
      simp [Sym.utf8CharCount, Sym.utf8CharCountAcc, appendSymToWire, decodeSymCharsRev,
        Sym.reverse, reverseAcc_eq_prependRev]
    | cons b rest =>
      exfalso
      have hpos : 0 < Sym.length (.cons b rest) := by
        unfold Sym.length Sym.lengthAcc
        have hge : ∀ (r : Sym) (k : Nat), k ≤ Sym.lengthAcc r k := by
          intro r
          induction r with
          | nil => intro k; exact Nat.le_refl k
          | cons _ r' ihr => intro k; exact Nat.le_trans (Nat.le_succ k) (ihr (k + 1))
        exact hge rest 1
      omega
  | succ len ih =>
    have hlen_add : ∀ (r : Sym) (k : Nat), Sym.lengthAcc r k = Sym.lengthAcc r 0 + k := by
      intro r
      induction r with
      | nil => intro k; simp [Sym.lengthAcc]
      | cons _ r' ihr =>
        intro k
        unfold Sym.lengthAcc
        rw [ihr (k + 1), ihr 1]
        omega
    have hlen_cons : ∀ (b : Nat) (r : Sym), Sym.length (.cons b r) = Sym.length r + 1 := by
      intro b r
      change Sym.lengthAcc r (Nat.add 0 1) = Sym.lengthAcc r 0 + 1
      exact hlen_add r 1
    have hcnt_step_lead : ∀ (b : Nat) (r : Sym),
        (Nat.ble 128 b && Nat.ble b 191) = false →
        Sym.utf8CharCountAcc (.cons b r) 0 = Sym.utf8CharCountAcc r 1 := by
      intro b r hnc
      simp [Sym.utf8CharCountAcc, hnc]
    have hcnt_step_cont : ∀ (b : Nat) (r : Sym) (k : Nat),
        (Nat.ble 128 b && Nat.ble b 191) = true →
        Sym.utf8CharCountAcc (.cons b r) k = Sym.utf8CharCountAcc r k := by
      intro b r k hc
      simp [Sym.utf8CharCountAcc, hc]
    intro s tail acc hlen hv
    cases s with
    | nil =>
      simp [Sym.utf8CharCount, Sym.utf8CharCountAcc, appendSymToWire, decodeSymCharsRev,
        Sym.reverse, reverseAcc_eq_prependRev]
    | cons b0 r1 =>
      unfold Sym.validateUtf8 at hv
      by_cases h0 : b0 < 128
      · have hb0 : Nat.blt b0 128 = true := Nat.blt_eq.mpr h0
        simp only [hb0, ↓reduceIte] at hv
        have hcnt : Sym.utf8CharCount (.cons b0 r1) = Sym.utf8CharCount r1 + 1 := by
          have hnc : (Nat.ble 128 b0 && Nat.ble b0 191) = false := by
            cases hble : Nat.ble 128 b0
            · rfl
            · have := Nat.le_of_ble_eq_true hble; omega
          change Sym.utf8CharCountAcc (.cons b0 r1) 0 = Sym.utf8CharCountAcc r1 0 + 1
          rw [hcnt_step_lead b0 r1 hnc, utf8CharCountAcc_add r1 1]
        rw [hcnt, appendSymToWire, unboxByte_eq]
        unfold decodeSymCharsRev
        simp only [hb0, ↓reduceIte]
        have hle' : Sym.length r1 ≤ len := by rw [hlen_cons] at hlen; omega
        exact ih r1 tail (.cons b0 acc) hle' hv
      · have hb0 : Nat.blt b0 128 = false := by
          cases h : Nat.blt b0 128
          · rfl
          · exact False.elim (h0 (Nat.blt_eq.mp h))
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hv
        by_cases h2 : 194 ≤ b0 ∧ b0 ≤ 223
        · have hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) = true := by
            simp [Nat.ble_eq, h2.1, h2.2]
          simp only [hb2, ↓reduceIte] at hv
          cases r1 with
          | nil => simp at hv
          | cons b1 r2 =>
            by_cases hc1 : 128 ≤ b1 ∧ b1 ≤ 191
            · have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = true := by
                simp [Nat.ble_eq, hc1.1, hc1.2]
              simp only [hbc1, ↓reduceIte] at hv
              have hcnt : Sym.utf8CharCount (.cons b0 (.cons b1 r2)) = Sym.utf8CharCount r2 + 1 := by
                have hnc0 : (Nat.ble 128 b0 && Nat.ble b0 191) = false := by
                  cases hble : Nat.ble b0 191
                  · simp
                  · have := Nat.le_of_ble_eq_true hble; omega
                change Sym.utf8CharCountAcc (.cons b0 (.cons b1 r2)) 0 = Sym.utf8CharCountAcc r2 0 + 1
                rw [hcnt_step_lead b0 _ hnc0, hcnt_step_cont b1 _ 1 hbc1, utf8CharCountAcc_add r2 1]
              rw [hcnt, appendSymToWire, appendSymToWire, unboxByte_eq, unboxByte_eq]
              unfold decodeSymCharsRev
              simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb2, hbc1]
              have hle' : Sym.length r2 ≤ len := by
                rw [hlen_cons, hlen_cons] at hlen; omega
              exact ih r2 tail (.cons b1 (.cons b0 acc)) hle' hv
            · have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = false := by
                cases h1 : Nat.ble 128 b1 <;> cases h2' : Nat.ble b1 191 <;> simp
                exact hc1 ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2'⟩
              simp [hbc1] at hv
        · have hb2 : (Nat.ble 194 b0 && Nat.ble b0 223) = false := by
            cases h1 : Nat.ble 194 b0 <;> cases h2' : Nat.ble b0 223 <;> simp
            exact h2 ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2'⟩
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hv
          by_cases h3 : 224 ≤ b0 ∧ b0 ≤ 239
          · have hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) = true := by
              simp [Nat.ble_eq, h3.1, h3.2]
            simp only [hb3, ↓reduceIte] at hv
            cases r1 with
            | nil => simp at hv
            | cons b1 r2 =>
              cases r2 with
              | nil => simp at hv
              | cons b2 r3 =>
                dsimp only at hv
                let ok1 := if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
                           else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
                           else Nat.ble 128 b1 && Nat.ble b1 191
                by_cases hcond : (ok1 && Nat.ble 128 b2 && Nat.ble b2 191) = true
                · change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191) = true then Sym.validateUtf8 r3 else false) = true at hv
                  simp only [hcond, ↓reduceIte] at hv
                  have hparts : ok1 = true ∧ Nat.ble 128 b2 = true ∧ Nat.ble b2 191 = true := by
                    simp only [Bool.and_eq_true] at hcond
                    exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
                  have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = true := by
                    have hok1 := hparts.1
                    dsimp only [ok1] at hok1
                    by_cases heq224 : Nat.beq b0 224 = true
                    · simp only [heq224, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                      simp [Nat.ble_eq]; omega
                    · simp only [heq224, Bool.false_eq_true, ↓reduceIte] at hok1
                      by_cases heq237 : Nat.beq b0 237 = true
                      · simp only [heq237, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                        simp [Nat.ble_eq]; omega
                      · simp only [heq237, Bool.false_eq_true, ↓reduceIte] at hok1
                        exact hok1
                  have hbc2 : (Nat.ble 128 b2 && Nat.ble b2 191) = true := by
                    simp [hparts.2.1, hparts.2.2]
                  have hcnt : Sym.utf8CharCount (.cons b0 (.cons b1 (.cons b2 r3))) =
                      Sym.utf8CharCount r3 + 1 := by
                    have hnc0 : (Nat.ble 128 b0 && Nat.ble b0 191) = false := by
                      cases hble : Nat.ble b0 191
                      · simp
                      · have := Nat.le_of_ble_eq_true hble; omega
                    change Sym.utf8CharCountAcc (.cons b0 (.cons b1 (.cons b2 r3))) 0 =
                      Sym.utf8CharCountAcc r3 0 + 1
                    rw [hcnt_step_lead b0 _ hnc0, hcnt_step_cont b1 _ 1 hbc1,
                      hcnt_step_cont b2 _ 1 hbc2, utf8CharCountAcc_add r3 1]
                  rw [hcnt, appendSymToWire, appendSymToWire, appendSymToWire,
                    unboxByte_eq, unboxByte_eq, unboxByte_eq]
                  unfold decodeSymCharsRev
                  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb2, hb3]
                  change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191) = true then
                      decodeSymCharsRev (Sym.utf8CharCount r3) (appendSymToWire r3 tail)
                        (.cons b2 (.cons b1 (.cons b0 acc)))
                    else { ok := false, val := .nil, rest := .nil }) = _
                  simp only [hcond, ↓reduceIte]
                  have hle' : Sym.length r3 ≤ len := by
                    rw [hlen_cons, hlen_cons, hlen_cons] at hlen; omega
                  exact ih r3 tail (.cons b2 (.cons b1 (.cons b0 acc))) hle' hv
                · change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191) = true then Sym.validateUtf8 r3 else false) = true at hv
                  simp [hcond] at hv
          · have hb3 : (Nat.ble 224 b0 && Nat.ble b0 239) = false := by
              cases h1 : Nat.ble 224 b0 <;> cases h2' : Nat.ble b0 239 <;> simp
              exact h3 ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2'⟩
            simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases h4 : 240 ≤ b0 ∧ b0 ≤ 244
            · have hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) = true := by
                simp [Nat.ble_eq, h4.1, h4.2]
              simp only [hb4, ↓reduceIte] at hv
              cases r1 with
              | nil => simp at hv
              | cons b1 r2 =>
                cases r2 with
                | nil => simp at hv
                | cons b2 r3 =>
                  cases r3 with
                  | nil => simp at hv
                  | cons b3 r4 =>
                    dsimp only at hv
                    let ok1 := if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
                               else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
                               else Nat.ble 128 b1 && Nat.ble b1 191
                    by_cases hcond : (ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
                                      Nat.ble 128 b3 && Nat.ble b3 191) = true
                    · change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
                                  Nat.ble 128 b3 && Nat.ble b3 191) = true then Sym.validateUtf8 r4 else false) = true at hv
                      simp only [hcond, ↓reduceIte] at hv
                      have hparts : ok1 = true ∧ Nat.ble 128 b2 = true ∧ Nat.ble b2 191 = true ∧
                          Nat.ble 128 b3 = true ∧ Nat.ble b3 191 = true := by
                        simp only [Bool.and_eq_true] at hcond
                        exact ⟨hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩
                      have hbc1 : (Nat.ble 128 b1 && Nat.ble b1 191) = true := by
                        have hok1 := hparts.1
                        dsimp only [ok1] at hok1
                        by_cases heq240 : Nat.beq b0 240 = true
                        · simp only [heq240, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                          simp [Nat.ble_eq]; omega
                        · simp only [heq240, Bool.false_eq_true, ↓reduceIte] at hok1
                          by_cases heq244 : Nat.beq b0 244 = true
                          · simp only [heq244, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hok1
                            simp [Nat.ble_eq]; omega
                          · simp only [heq244, Bool.false_eq_true, ↓reduceIte] at hok1
                            exact hok1
                      have hbc2 : (Nat.ble 128 b2 && Nat.ble b2 191) = true := by
                        simp [hparts.2.1, hparts.2.2.1]
                      have hbc3 : (Nat.ble 128 b3 && Nat.ble b3 191) = true := by
                        simp [hparts.2.2.2.1, hparts.2.2.2.2]
                      have hcnt : Sym.utf8CharCount (.cons b0 (.cons b1 (.cons b2 (.cons b3 r4)))) =
                          Sym.utf8CharCount r4 + 1 := by
                        have hnc0 : (Nat.ble 128 b0 && Nat.ble b0 191) = false := by
                          cases hble : Nat.ble b0 191
                          · simp
                          · have := Nat.le_of_ble_eq_true hble; omega
                        change Sym.utf8CharCountAcc (.cons b0 (.cons b1 (.cons b2 (.cons b3 r4)))) 0 =
                          Sym.utf8CharCountAcc r4 0 + 1
                        rw [hcnt_step_lead b0 _ hnc0, hcnt_step_cont b1 _ 1 hbc1,
                          hcnt_step_cont b2 _ 1 hbc2, hcnt_step_cont b3 _ 1 hbc3,
                          utf8CharCountAcc_add r4 1]
                      rw [hcnt, appendSymToWire, appendSymToWire, appendSymToWire, appendSymToWire,
                        unboxByte_eq, unboxByte_eq, unboxByte_eq, unboxByte_eq]
                      unfold decodeSymCharsRev
                      simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb2, hb3, hb4]
                      change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
                                  Nat.ble 128 b3 && Nat.ble b3 191) = true then
                          decodeSymCharsRev (Sym.utf8CharCount r4) (appendSymToWire r4 tail)
                            (.cons b3 (.cons b2 (.cons b1 (.cons b0 acc))))
                        else { ok := false, val := .nil, rest := .nil }) = _
                      simp only [hcond, ↓reduceIte]
                      have hle' : Sym.length r4 ≤ len := by
                        rw [hlen_cons, hlen_cons, hlen_cons, hlen_cons] at hlen; omega
                      exact ih r4 tail (.cons b3 (.cons b2 (.cons b1 (.cons b0 acc)))) hle' hv
                    · change (if (ok1 && Nat.ble 128 b2 && Nat.ble b2 191 &&
                                  Nat.ble 128 b3 && Nat.ble b3 191) = true then Sym.validateUtf8 r4 else false) = true at hv
                      simp [hcond] at hv
            · have hb4 : (Nat.ble 240 b0 && Nat.ble b0 244) = false := by
                cases h1 : Nat.ble 240 b0 <;> cases h2' : Nat.ble b0 244 <;> simp
                exact h4 ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2'⟩
              simp [hb4] at hv

theorem decodeSym_encodeSymAcc (s : Sym) (tail : ByteList) (hv : Sym.validateUtf8 s = true) :
    decodeSym (encodeSymAcc s tail) = { ok := true, val := s, rest := tail } := by
  unfold decodeSym encodeSymAcc
  rw [decodeVarNat_encodeVarNat]
  exact decodeSymCharsRev_appendSymToWire_go (Sym.length s) s tail .nil (Nat.le_refl _) hv

theorem encodeSymAcc_inj_prefix {s₁ s₂ : Sym} {t₁ t₂ : ByteList}
    (hv₁ : Sym.validateUtf8 s₁ = true) (hv₂ : Sym.validateUtf8 s₂ = true)
    (heq : encodeSymAcc s₁ t₁ = encodeSymAcc s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have d1 := decodeSym_encodeSymAcc s₁ t₁ hv₁
  have d2 := decodeSym_encodeSymAcc s₂ t₂ hv₂
  rw [heq] at d1
  rw [d1] at d2
  cases d2
  exact ⟨rfl, rfl⟩

def symOfUInt8List : List UInt8 → Sym
  | [] => .nil
  | b :: rest => .cons b.toNat (symOfUInt8List rest)

theorem symOfUInt8List_append : ∀ (xs ys : List UInt8),
    symOfUInt8List (xs ++ ys) = Sym.append (symOfUInt8List xs) (symOfUInt8List ys)
  | [], _ => rfl
  | _ :: xs, ys => congrArg (Ix.Frontend.ByteList.cons _) (symOfUInt8List_append xs ys)

theorem symOfUInt8List_eq_foldr : ∀ (xs : List UInt8),
    xs.foldr (fun b acc => Ix.Frontend.ByteList.cons b.toNat acc) Ix.Frontend.ByteList.nil = symOfUInt8List xs
  | [] => rfl
  | _ :: xs => congrArg (Ix.Frontend.ByteList.cons _) (symOfUInt8List_eq_foldr xs)

theorem symOfUInt8List_inj : Function.Injective symOfUInt8List := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys
    · rfl
    · cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      injection h with hb hr
      have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hb)
      subst hxy
      exact congrArg (List.cons x) (ih hr)

theorem u8ListEncodeAcc_spec : ∀ (bs : List UInt8) (tail : ByteList),
    (u8ListEncodeAcc bs tail).count = Sym.utf8CharCount (symOfUInt8List bs) ∧
    (u8ListEncodeAcc bs tail).bytes = appendSymToWire (symOfUInt8List bs) tail
  | [], tail => by
    simp [u8ListEncodeAcc, symOfUInt8List, Sym.utf8CharCount, Sym.utf8CharCountAcc, appendSymToWire]
  | b :: rest, tail => by
    obtain ⟨hc, hb⟩ := u8ListEncodeAcc_spec rest tail
    refine ⟨?_, ?_⟩
    · simp only [u8ListEncodeAcc, symOfUInt8List, Sym.utf8CharCount, Sym.utf8CharCountAcc,
        unboxByte_eq]
      split
      · exact hc
      · rw [hc, utf8CharCountAcc_add _ 1]; rfl
    · simp only [u8ListEncodeAcc, symOfUInt8List, appendSymToWire, unboxByte_eq, hb]

theorem encodeStringAcc_eq_encodeSymAcc (s : String) (tail : ByteList) :
    encodeStringAcc s tail = encodeSymAcc (Sym.ofString s) tail := by
  unfold encodeStringAcc encodeSymAcc Sym.ofString
  rw [String.toUTF8_eq_toByteArray]
  dsimp only
  rw [symOfUInt8List_eq_foldr]
  obtain ⟨hc, hb⟩ := u8ListEncodeAcc_spec s.toByteArray.data.toList tail
  rw [hc, hb]

theorem validateUtf8_utf8EncodeChar_append (c : Char) (r : Sym)
    (hr : Sym.validateUtf8 r = true) :
    Sym.validateUtf8 (Sym.append (symOfUInt8List (String.utf8EncodeChar c)) r) = true := by
  have hvalid : c.val.toNat < 0xd800 ∨ (0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000) := by
    have hv := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at hv
    exact hv
  have hof : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun _ => by simp
  unfold String.utf8EncodeChar
  dsimp only
  split
  · rename_i h1
    simp only [symOfUInt8List, Sym.append, hof]
    unfold Sym.validateUtf8
    have hlt : c.val.toNat % 256 < 128 := by omega
    have hblt : Nat.blt (c.val.toNat % 256) 128 = true := Nat.blt_eq.mpr hlt
    simp only [hblt, ↓reduceIte, hr]
  · rename_i h1
    split
    · rename_i h2
      simp only [symOfUInt8List, Sym.append, hof]
      unfold Sym.validateUtf8
      let b0 := (c.val.toNat / 64 % 32 + 192) % 256
      let b1 := (c.val.toNat % 64 + 128) % 256
      have hb0_ge : 194 ≤ b0 := by omega
      have hb0_le : b0 ≤ 223 := by omega
      have hb1_ge : 128 ≤ b1 := by omega
      have hb1_le : b1 ≤ 191 := by omega
      have hblt0 : Nat.blt b0 128 = false := by
        cases h : Nat.blt b0 128
        · rfl
        · have := Nat.blt_eq.mp h; omega
      have hb0_ok : (Nat.ble 194 b0 && Nat.ble b0 223) = true := by simp [Nat.ble_eq, hb0_ge, hb0_le]
      have hb1_ok : (Nat.ble 128 b1 && Nat.ble b1 191) = true := by simp [Nat.ble_eq, hb1_ge, hb1_le]
      simp only [b0, b1] at hblt0 hb0_ok hb1_ok
      simp only [hblt0, Bool.false_eq_true, ↓reduceIte, hb0_ok, hb1_ok, hr]
    · rename_i h2
      split
      · rename_i h3
        simp only [symOfUInt8List, Sym.append, hof]
        unfold Sym.validateUtf8
        let b0 := (c.val.toNat / 4096 % 16 + 224) % 256
        let b1 := (c.val.toNat / 64 % 64 + 128) % 256
        let b2 := (c.val.toNat % 64 + 128) % 256
        have hb0_ge : 224 ≤ b0 := by omega
        have hb0_le : b0 ≤ 239 := by omega
        have hb1_ge : 128 ≤ b1 := by omega
        have hb1_le : b1 ≤ 191 := by omega
        have hb2_ge : 128 ≤ b2 := by omega
        have hb2_le : b2 ≤ 191 := by omega
        have hblt0 : Nat.blt b0 128 = false := by
          cases h : Nat.blt b0 128
          · rfl
          · have := Nat.blt_eq.mp h; omega
        have hble2 : (Nat.ble 194 b0 && Nat.ble b0 223) = false := by
          cases h : Nat.ble b0 223
          · simp
          · have := Nat.le_of_ble_eq_true h; omega
        have hb0_ok : (Nat.ble 224 b0 && Nat.ble b0 239) = true := by simp [Nat.ble_eq, hb0_ge, hb0_le]
        have hb2_ok1 : Nat.ble 128 b2 = true := Nat.ble_eq.mpr hb2_ge
        have hb2_ok2 : Nat.ble b2 191 = true := Nat.ble_eq.mpr hb2_le
        have hok1 : (if Nat.beq b0 224 then Nat.ble 160 b1 && Nat.ble b1 191
            else if Nat.beq b0 237 then Nat.ble 128 b1 && Nat.ble b1 159
            else Nat.ble 128 b1 && Nat.ble b1 191) = true := by
          by_cases heq224 : Nat.beq b0 224 = true
          · have hb0_224 : b0 = 224 := Nat.eq_of_beq_eq_true heq224
            simp only [heq224, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
            omega
          · simp only [heq224, Bool.false_eq_true, ↓reduceIte]
            by_cases heq237 : Nat.beq b0 237 = true
            · have hb0_237 : b0 = 237 := Nat.eq_of_beq_eq_true heq237
              simp only [heq237, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
              omega
            · simp only [heq237, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
              exact ⟨hb1_ge, hb1_le⟩
        simp only [b0, b1, b2] at hblt0 hble2 hb0_ok hok1 hb2_ok1 hb2_ok2
        simp only [hblt0, hble2, Bool.false_eq_true, ↓reduceIte, hb0_ok, hok1, hb2_ok1, hb2_ok2,
          Bool.and_self, hr]
      · rename_i h3
        simp only [symOfUInt8List, Sym.append, hof]
        unfold Sym.validateUtf8
        let b0 := (c.val.toNat / 262144 % 8 + 240) % 256
        let b1 := (c.val.toNat / 4096 % 64 + 128) % 256
        let b2 := (c.val.toNat / 64 % 64 + 128) % 256
        let b3 := (c.val.toNat % 64 + 128) % 256
        have hb0_ge : 240 ≤ b0 := by omega
        have hb0_le : b0 ≤ 244 := by omega
        have hb1_ge : 128 ≤ b1 := by omega
        have hb1_le : b1 ≤ 191 := by omega
        have hb2_ge : 128 ≤ b2 := by omega
        have hb2_le : b2 ≤ 191 := by omega
        have hb3_ge : 128 ≤ b3 := by omega
        have hb3_le : b3 ≤ 191 := by omega
        have hblt0 : Nat.blt b0 128 = false := by
          cases h : Nat.blt b0 128
          · rfl
          · have := Nat.blt_eq.mp h; omega
        have hble2 : (Nat.ble 194 b0 && Nat.ble b0 223) = false := by
          cases h : Nat.ble b0 223
          · simp
          · have := Nat.le_of_ble_eq_true h; omega
        have hble3 : (Nat.ble 224 b0 && Nat.ble b0 239) = false := by
          cases h : Nat.ble b0 239
          · simp
          · have := Nat.le_of_ble_eq_true h; omega
        have hb0_ok : (Nat.ble 240 b0 && Nat.ble b0 244) = true := by simp [Nat.ble_eq, hb0_ge, hb0_le]
        have hb2_ok1 : Nat.ble 128 b2 = true := Nat.ble_eq.mpr hb2_ge
        have hb2_ok2 : Nat.ble b2 191 = true := Nat.ble_eq.mpr hb2_le
        have hb3_ok1 : Nat.ble 128 b3 = true := Nat.ble_eq.mpr hb3_ge
        have hb3_ok2 : Nat.ble b3 191 = true := Nat.ble_eq.mpr hb3_le
        have hok1 : (if Nat.beq b0 240 then Nat.ble 144 b1 && Nat.ble b1 191
            else if Nat.beq b0 244 then Nat.ble 128 b1 && Nat.ble b1 143
            else Nat.ble 128 b1 && Nat.ble b1 191) = true := by
          by_cases heq240 : Nat.beq b0 240 = true
          · have hb0_240 : b0 = 240 := Nat.eq_of_beq_eq_true heq240
            simp only [heq240, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
            omega
          · simp only [heq240, Bool.false_eq_true, ↓reduceIte]
            by_cases heq244 : Nat.beq b0 244 = true
            · have hb0_244 : b0 = 244 := Nat.eq_of_beq_eq_true heq244
              simp only [heq244, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
              omega
            · simp only [heq244, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
              exact ⟨hb1_ge, hb1_le⟩
        simp only [b0, b1, b2, b3] at hblt0 hble2 hble3 hb0_ok hok1 hb2_ok1 hb2_ok2 hb3_ok1 hb3_ok2
        simp only [hblt0, hble2, hble3, Bool.false_eq_true, ↓reduceIte, hb0_ok, hok1,
          hb2_ok1, hb2_ok2, hb3_ok1, hb3_ok2, Bool.and_self, hr]

theorem validateUtf8_flatMap_utf8EncodeChar : ∀ (cs : List Char),
    Sym.validateUtf8 (symOfUInt8List (cs.flatMap String.utf8EncodeChar)) = true
  | [] => rfl
  | c :: cs => by
    simp only [List.flatMap_cons, symOfUInt8List_append]
    exact validateUtf8_utf8EncodeChar_append c _ (validateUtf8_flatMap_utf8EncodeChar cs)

theorem validateUtf8_ofString (s : String) : Sym.validateUtf8 (Sym.ofString s) = true := by
  unfold Sym.ofString
  rw [String.toUTF8_eq_toByteArray, symOfUInt8List_eq_foldr]
  obtain ⟨m, hm⟩ := s.isValidUTF8
  rw [hm]
  simpa [List.utf8Encode] using validateUtf8_flatMap_utf8EncodeChar m

theorem ofString_injective : Function.Injective Sym.ofString := by
  intro s₁ s₂ h
  unfold Sym.ofString at h
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray,
    symOfUInt8List_eq_foldr, symOfUInt8List_eq_foldr] at h
  have hl : s₁.toByteArray.data.toList = s₂.toByteArray.data.toList := symOfUInt8List_inj h
  have hba : s₁.toByteArray = s₂.toByteArray := by
    cases hb1 : s₁.toByteArray with | mk a1 =>
    cases hb2 : s₂.toByteArray with | mk a2 =>
    rw [hb1, hb2] at hl
    cases a1; cases a2
    simp only at hl
    subst hl
    rfl
  cases s₁; cases s₂
  cases hba
  rfl

theorem encodeStringAcc_inj_prefix (s₁ s₂ : String) (t₁ t₂ : ByteList)
    (h : encodeStringAcc s₁ t₁ = encodeStringAcc s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  rw [encodeStringAcc_eq_encodeSymAcc, encodeStringAcc_eq_encodeSymAcc] at h
  obtain ⟨hs, ht⟩ := encodeSymAcc_inj_prefix (validateUtf8_ofString s₁) (validateUtf8_ofString s₂) h
  exact ⟨ofString_injective hs, ht⟩

/-- Predicate asserting every `Sym` component inside an `FName` is valid RFC 3629 UTF-8. -/
def FName.ValidUtf8 : FName → Prop
  | .anon => True
  | .str p s => FName.ValidUtf8 p ∧ Sym.validateUtf8 s = true
  | .num p _ => FName.ValidUtf8 p

theorem encodeFNameAcc_inj_prefix :
    ∀ (n₁ n₂ : FName) (t₁ t₂ : ByteList),
      FName.ValidUtf8 n₁ → FName.ValidUtf8 n₂ →
      encodeFNameAcc n₁ t₁ = encodeFNameAcc n₂ t₂ → n₁ = n₂ ∧ t₁ = t₂
  | .anon, .anon, _, _, _, _, h => by
    injection h with _ ht
    exact ⟨rfl, ht⟩
  | .str p₁ s₁, .str p₂ s₂, t₁, t₂, ⟨hp₁, hs₁⟩, ⟨hp₂, hs₂⟩, h => by
    injection h with _ hrest
    obtain ⟨hp, hr⟩ := encodeFNameAcc_inj_prefix p₁ p₂ _ _ hp₁ hp₂ hrest
    obtain ⟨hs, ht⟩ := encodeSymAcc_inj_prefix hs₁ hs₂ hr
    exact ⟨by rw [hp, hs], ht⟩
  | .num p₁ k₁, .num p₂ k₂, t₁, t₂, hp₁, hp₂, h => by
    injection h with _ hrest
    obtain ⟨hp, hr⟩ := encodeFNameAcc_inj_prefix p₁ p₂ _ _ hp₁ hp₂ hrest
    obtain ⟨hk, ht⟩ := encodeVarNat_inj_prefix k₁ k₂ t₁ t₂ hr
    exact ⟨by rw [hp, hk], ht⟩
  | .anon, .str .., _, _, _, _, h | .anon, .num .., _, _, _, _, h
  | .str .., .anon, _, _, _, _, h | .str .., .num .., _, _, _, _, h
  | .num .., .anon, _, _, _, _, h | .num .., .str .., _, _, _, _, h => by
    cases h

/-- Strip position info (`FSourceInfo`) and raw identifier text (`rawVal`) from `Stx`. -/
def Stx.stripInfo : Stx → Stx
  | .missing => .missing
  | .atom _ v => .atom .none v
  | .ident _ _ v => .ident .none .nil v
  | .node _ k args => .node .none k (Stx.stripInfo args)
  | .snil => .snil
  | .scons h t => .scons (Stx.stripInfo h) (Stx.stripInfo t)

mutual
/-- Well-formed non-list `Stx` node with valid UTF-8 atoms/identifiers and proper arg lists. -/
def Stx.WellFormed : Stx → Prop
  | .missing => True
  | .atom _ v => Sym.validateUtf8 v = true
  | .ident _ _ v => FName.ValidUtf8 v
  | .node _ k args => FName.ValidUtf8 k ∧ Stx.WellFormedList args
  | .snil => False
  | .scons _ _ => False

/-- Well-formed `.snil`/`.scons` argument spine of well-formed `Stx` nodes. -/
def Stx.WellFormedList : Stx → Prop
  | .snil => True
  | .scons h t => Stx.WellFormed h ∧ Stx.WellFormedList t
  | _ => False
end

theorem stx_sizeAux_add : ∀ (s : Stx) (k : Nat), Stx.sizeAux s k = Stx.sizeAux s 0 + k
  | .scons _ t, k => by
    unfold Stx.sizeAux
    rw [stx_sizeAux_add t (k + 1), stx_sizeAux_add t 1]
    omega
  | .missing, _ | .node .., _ | .atom .., _ | .ident .., _ | .snil, _ => by
    simp [Stx.sizeAux]

theorem stx_size_scons (h t : Stx) : (Stx.scons h t).size = t.size + 1 := by
  change Stx.sizeAux t (0 + 1) = Stx.sizeAux t 0 + 1
  exact stx_sizeAux_add t 1

theorem stx_size_snil : Stx.snil.size = 0 := rfl

mutual
theorem encodeSyntaxAcc_inj_prefix :
    ∀ (s₁ s₂ : Stx) (t₁ t₂ : ByteList),
      Stx.WellFormed s₁ → Stx.WellFormed s₂ →
      encodeSyntaxAcc s₁ t₁ = encodeSyntaxAcc s₂ t₂ →
      Stx.stripInfo s₁ = Stx.stripInfo s₂ ∧ t₁ = t₂
  | .missing, .missing, _, _, _, _, h => by
    injection h with _ ht
    exact ⟨rfl, ht⟩
  | .atom _ v₁, .atom _ v₂, t₁, t₂, hv₁, hv₂, h => by
    injection h with _ hrest
    obtain ⟨hv, ht⟩ := encodeSymAcc_inj_prefix hv₁ hv₂ hrest
    exact ⟨by simp [Stx.stripInfo, hv], ht⟩
  | .ident _ _ v₁, .ident _ _ v₂, t₁, t₂, hv₁, hv₂, h => by
    injection h with _ hrest
    obtain ⟨hv, ht⟩ := encodeFNameAcc_inj_prefix v₁ v₂ t₁ t₂ hv₁ hv₂ hrest
    exact ⟨by simp [Stx.stripInfo, hv], ht⟩
  | .node _ k₁ a₁, .node _ k₂ a₂, t₁, t₂, ⟨hk₁, ha₁⟩, ⟨hk₂, ha₂⟩, h => by
    injection h with _ hrest
    obtain ⟨hk, hr1⟩ := encodeFNameAcc_inj_prefix k₁ k₂ _ _ hk₁ hk₂ hrest
    obtain ⟨hsz, hr2⟩ := encodeVarNat_inj_prefix a₁.size a₂.size _ _ hr1
    obtain ⟨ha, ht⟩ := encodeSyntaxList_inj_prefix a₁ a₂ t₁ t₂ ha₁ ha₂ hsz hr2
    exact ⟨by simp [Stx.stripInfo, hk, ha], ht⟩
  | .snil, _, _, _, hw₁, _, _ => False.elim hw₁
  | .scons .., _, _, _, hw₁, _, _ => False.elim hw₁
  | _, .snil, _, _, _, hw₂, _ => False.elim hw₂
  | _, .scons .., _, _, _, hw₂, _ => False.elim hw₂
  | .missing, .atom .., _, _, _, _, h | .missing, .ident .., _, _, _, _, h | .missing, .node .., _, _, _, _, h
  | .atom .., .missing, _, _, _, _, h | .atom .., .ident .., _, _, _, _, h | .atom .., .node .., _, _, _, _, h
  | .ident .., .missing, _, _, _, _, h | .ident .., .atom .., _, _, _, _, h | .ident .., .node .., _, _, _, _, h
  | .node .., .missing, _, _, _, _, h | .node .., .atom .., _, _, _, _, h | .node .., .ident .., _, _, _, _, h => by
    cases h

theorem encodeSyntaxList_inj_prefix :
    ∀ (a₁ a₂ : Stx) (t₁ t₂ : ByteList),
      Stx.WellFormedList a₁ → Stx.WellFormedList a₂ →
      a₁.size = a₂.size →
      encodeSyntaxAcc a₁ t₁ = encodeSyntaxAcc a₂ t₂ →
      Stx.stripInfo a₁ = Stx.stripInfo a₂ ∧ t₁ = t₂
  | .snil, .snil, _, _, _, _, _, h => ⟨rfl, h⟩
  | .snil, .scons h₂ r₂, _, _, _, _, hsz, _ => by
    rw [stx_size_snil, stx_size_scons] at hsz; omega
  | .scons h₁ r₁, .snil, _, _, _, _, hsz, _ => by
    rw [stx_size_snil, stx_size_scons] at hsz; omega
  | .scons h₁ r₁, .scons h₂ r₂, t₁, t₂, ⟨hw₁, hl₁⟩, ⟨hw₂, hl₂⟩, hsz, h => by
    rw [stx_size_scons, stx_size_scons] at hsz
    have hsz' : r₁.size = r₂.size := by omega
    unfold encodeSyntaxAcc at h
    obtain ⟨hh, hr⟩ := encodeSyntaxAcc_inj_prefix h₁ h₂ _ _ hw₁ hw₂ h
    obtain ⟨hrest, ht⟩ := encodeSyntaxList_inj_prefix r₁ r₂ t₁ t₂ hl₁ hl₂ hsz' hr
    exact ⟨by simp [Stx.stripInfo, hh, hrest], ht⟩
  | .missing, _, _, _, hl₁, _, _, _ | .node .., _, _, _, hl₁, _, _, _
  | .atom .., _, _, _, hl₁, _, _, _ | .ident .., _, _, _, hl₁, _, _, _ => False.elim hl₁
  | _, .missing, _, _, _, hl₂, _, _ | _, .node .., _, _, _, hl₂, _, _
  | _, .atom .., _, _, _, hl₂, _, _ | _, .ident .., _, _, _, hl₂, _, _ => False.elim hl₂
end

theorem encodeSyntaxAcc_injective {s₁ s₂ : Stx}
    (hw₁ : Stx.WellFormed s₁) (hw₂ : Stx.WellFormed s₂)
    (h : encodeSyntaxAcc s₁ .nil = encodeSyntaxAcc s₂ .nil) :
    Stx.stripInfo s₁ = Stx.stripInfo s₂ :=
  (encodeSyntaxAcc_inj_prefix s₁ s₂ .nil .nil hw₁ hw₂ h).1

/-! ### Alpha-Canonical Environment Injectivity (`encodeAlphaEnv`) -/

def emptyHash : Address := ⟨ByteArray.empty⟩

def nameStripHash : Ix.Name → Ix.Name
  | .anonymous _ => .anonymous emptyHash
  | .str p s _ => .str (nameStripHash p) s emptyHash
  | .num p n _ => .num (nameStripHash p) n emptyHash

def levelStripHash : Ix.Level → Ix.Level
  | .zero _ => .zero emptyHash
  | .succ u _ => .succ (levelStripHash u) emptyHash
  | .max u v _ => .max (levelStripHash u) (levelStripHash v) emptyHash
  | .imax u v _ => .imax (levelStripHash u) (levelStripHash v) emptyHash
  | .param n _ => .param (nameStripHash n) emptyHash
  | .mvar n _ => .mvar (nameStripHash n) emptyHash

def preresolvedStripHash : Ix.SyntaxPreresolved → Ix.SyntaxPreresolved
  | .namespace nm => .namespace (nameStripHash nm)
  | .decl nm aliases => .decl (nameStripHash nm) aliases

mutual
def ixSyntaxStripHash : Ix.Syntax → Ix.Syntax
  | .missing => .missing
  | .node info kind ⟨xs⟩ => .node info (nameStripHash kind) ⟨ixSyntaxListStripHash xs⟩
  | .atom info val => .atom info val
  | .ident info rawVal val pre =>
    .ident info rawVal (nameStripHash val) ⟨pre.toList.map preresolvedStripHash⟩

def ixSyntaxListStripHash : List Ix.Syntax → List Ix.Syntax
  | [] => []
  | s :: ss => ixSyntaxStripHash s :: ixSyntaxListStripHash ss
end

def dataValueStripHash : Ix.DataValue → Ix.DataValue
  | .ofString s => .ofString s
  | .ofBool b => .ofBool b
  | .ofName n => .ofName (nameStripHash n)
  | .ofNat n => .ofNat n
  | .ofInt i => .ofInt i
  | .ofSyntax s => .ofSyntax (ixSyntaxStripHash s)

def exprAlphaCanon : Ix.Expr → Ix.Expr
  | .bvar i _ => .bvar i emptyHash
  | .sort u _ => .sort (levelStripHash u) emptyHash
  | .const n us _ => .const (nameStripHash n) ⟨us.toList.map levelStripHash⟩ emptyHash
  | .app f a _ => .app (exprAlphaCanon f) (exprAlphaCanon a) emptyHash
  | .lam _ a b bi _ => .lam (.anonymous emptyHash) (exprAlphaCanon a) (exprAlphaCanon b) bi emptyHash
  | .forallE _ a b bi _ => .forallE (.anonymous emptyHash) (exprAlphaCanon a) (exprAlphaCanon b) bi emptyHash
  | .letE _ t v b nd _ => .letE (.anonymous emptyHash) (exprAlphaCanon t) (exprAlphaCanon v) (exprAlphaCanon b) nd emptyHash
  | .lit l _ => .lit l emptyHash
  | .mdata d e _ =>
    .mdata ⟨d.toList.map (fun (n, v) => (nameStripHash n, dataValueStripHash v))⟩ (exprAlphaCanon e) emptyHash
  | .proj n i e _ => .proj (nameStripHash n) i (exprAlphaCanon e) emptyHash
  | .fvar n _ => .fvar (nameStripHash n) emptyHash
  | .mvar n _ => .mvar (nameStripHash n) emptyHash

def constValAlphaCanon (c : Ix.ConstantVal) : Ix.ConstantVal :=
  { name := nameStripHash c.name
    levelParams := ⟨c.levelParams.toList.map nameStripHash⟩
    type := exprAlphaCanon c.type }

def recursorRuleAlphaCanon (r : Ix.RecursorRule) : Ix.RecursorRule :=
  { ctor := nameStripHash r.ctor
    nfields := r.nfields
    rhs := exprAlphaCanon r.rhs }

def constantInfoAlphaCanon : Ix.ConstantInfo → Ix.ConstantInfo
  | .axiomInfo v => .axiomInfo { cnst := constValAlphaCanon v.cnst, isUnsafe := v.isUnsafe }
  | .defnInfo v => .defnInfo {
      cnst := constValAlphaCanon v.cnst
      value := exprAlphaCanon v.value
      hints := v.hints
      safety := v.safety
      all := ⟨v.all.toList.map nameStripHash⟩ }
  | .thmInfo v => .thmInfo {
      cnst := constValAlphaCanon v.cnst
      value := exprAlphaCanon v.value
      all := ⟨v.all.toList.map nameStripHash⟩ }
  | .opaqueInfo v => .opaqueInfo {
      cnst := constValAlphaCanon v.cnst
      value := exprAlphaCanon v.value
      isUnsafe := v.isUnsafe
      all := ⟨v.all.toList.map nameStripHash⟩ }
  | .quotInfo v => .quotInfo { cnst := constValAlphaCanon v.cnst, kind := v.kind }
  | .inductInfo v => .inductInfo {
      cnst := constValAlphaCanon v.cnst
      numParams := v.numParams
      numIndices := v.numIndices
      all := ⟨v.all.toList.map nameStripHash⟩
      ctors := ⟨v.ctors.toList.map nameStripHash⟩
      numNested := v.numNested
      isRec := v.isRec
      isUnsafe := v.isUnsafe
      isReflexive := v.isReflexive }
  | .ctorInfo v => .ctorInfo {
      cnst := constValAlphaCanon v.cnst
      induct := nameStripHash v.induct
      cidx := v.cidx
      numParams := v.numParams
      numFields := v.numFields
      isUnsafe := v.isUnsafe }
  | .recInfo v => .recInfo {
      cnst := constValAlphaCanon v.cnst
      all := ⟨v.all.toList.map nameStripHash⟩
      numParams := v.numParams
      numIndices := v.numIndices
      numMotives := v.numMotives
      numMinors := v.numMinors
      rules := ⟨v.rules.toList.map recursorRuleAlphaCanon⟩
      k := v.k
      isUnsafe := v.isUnsafe }

theorem encodeNameAcc_inj_prefix :
    ∀ (n₁ n₂ : Ix.Name) (t₁ t₂ : ByteList),
      encodeNameAcc n₁ t₁ = encodeNameAcc n₂ t₂ →
      nameStripHash n₁ = nameStripHash n₂ ∧ t₁ = t₂
  | .anonymous _, .anonymous _, _, _, h => by
    injection h with _ ht; exact ⟨rfl, ht⟩
  | .str p₁ s₁ _, .str p₂ s₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hp, hr1⟩ := encodeNameAcc_inj_prefix p₁ p₂ _ _ hr
    obtain ⟨hs, ht⟩ := encodeStringAcc_inj_prefix s₁ s₂ t₁ t₂ hr1
    exact ⟨by simp [nameStripHash, hp, hs], ht⟩
  | .num p₁ k₁ _, .num p₂ k₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hp, hr1⟩ := encodeNameAcc_inj_prefix p₁ p₂ _ _ hr
    obtain ⟨hk, ht⟩ := encodeVarNat_inj_prefix k₁ k₂ t₁ t₂ hr1
    exact ⟨by simp [nameStripHash, hp, hk], ht⟩
  | .anonymous _, .str .., _, _, h | .anonymous _, .num .., _, _, h
  | .str .., .anonymous _, _, _, h | .str .., .num .., _, _, h
  | .num .., .anonymous _, _, _, h | .num .., .str .., _, _, h => by cases h

theorem encodeNamesListAcc_inj_prefix :
    ∀ (xs ys : List Ix.Name) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeNamesListAcc xs t₁ = encodeNamesListAcc ys t₂ →
      xs.map nameStripHash = ys.map nameStripHash ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hn, hr⟩ := encodeNameAcc_inj_prefix x y _ _ h
    obtain ⟨hs, ht⟩ := encodeNamesListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [hn, hs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem encodeNamesAcc_inj_prefix (a₁ a₂ : Array Ix.Name) (t₁ t₂ : ByteList)
    (h : encodeNamesAcc a₁ t₁ = encodeNamesAcc a₂ t₂) :
    a₁.toList.map nameStripHash = a₂.toList.map nameStripHash ∧ t₁ = t₂ := by
  unfold encodeNamesAcc at h
  obtain ⟨hlen, hr⟩ := encodeVarNat_inj_prefix a₁.toList.length a₂.toList.length _ _ h
  exact encodeNamesListAcc_inj_prefix a₁.toList a₂.toList t₁ t₂ hlen hr

theorem encodeLevelAcc_inj_prefix :
    ∀ (u₁ u₂ : Ix.Level) (t₁ t₂ : ByteList),
      encodeLevelAcc u₁ t₁ = encodeLevelAcc u₂ t₂ →
      levelStripHash u₁ = levelStripHash u₂ ∧ t₁ = t₂
  | .zero _, .zero _, _, _, h => by injection h with _ ht; exact ⟨rfl, ht⟩
  | .succ a₁ _, .succ a₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨ha, ht⟩ := encodeLevelAcc_inj_prefix a₁ a₂ t₁ t₂ hr
    exact ⟨by simp [levelStripHash, ha], ht⟩
  | .max a₁ b₁ _, .max a₂ b₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨ha, hr1⟩ := encodeLevelAcc_inj_prefix a₁ a₂ _ _ hr
    obtain ⟨hb, ht⟩ := encodeLevelAcc_inj_prefix b₁ b₂ t₁ t₂ hr1
    exact ⟨by simp [levelStripHash, ha, hb], ht⟩
  | .imax a₁ b₁ _, .imax a₂ b₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨ha, hr1⟩ := encodeLevelAcc_inj_prefix a₁ a₂ _ _ hr
    obtain ⟨hb, ht⟩ := encodeLevelAcc_inj_prefix b₁ b₂ t₁ t₂ hr1
    exact ⟨by simp [levelStripHash, ha, hb], ht⟩
  | .param n₁ _, .param n₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [levelStripHash, hn], ht⟩
  | .mvar n₁ _, .mvar n₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [levelStripHash, hn], ht⟩
  | .zero _, .succ .., _, _, h | .zero _, .max .., _, _, h | .zero _, .imax .., _, _, h
  | .zero _, .param .., _, _, h | .zero _, .mvar .., _, _, h
  | .succ .., .zero _, _, _, h | .succ .., .max .., _, _, h | .succ .., .imax .., _, _, h
  | .succ .., .param .., _, _, h | .succ .., .mvar .., _, _, h
  | .max .., .zero _, _, _, h | .max .., .succ .., _, _, h | .max .., .imax .., _, _, h
  | .max .., .param .., _, _, h | .max .., .mvar .., _, _, h
  | .imax .., .zero _, _, _, h | .imax .., .succ .., _, _, h | .imax .., .max .., _, _, h
  | .imax .., .param .., _, _, h | .imax .., .mvar .., _, _, h
  | .param .., .zero _, _, _, h | .param .., .succ .., _, _, h | .param .., .max .., _, _, h
  | .param .., .imax .., _, _, h | .param .., .mvar .., _, _, h
  | .mvar .., .zero _, _, _, h | .mvar .., .succ .., _, _, h | .mvar .., .max .., _, _, h
  | .mvar .., .imax .., _, _, h | .mvar .., .param .., _, _, h => by cases h

theorem encodeLevelsListAcc_inj_prefix :
    ∀ (xs ys : List Ix.Level) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeLevelsListAcc xs t₁ = encodeLevelsListAcc ys t₂ →
      xs.map levelStripHash = ys.map levelStripHash ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hu, hr⟩ := encodeLevelAcc_inj_prefix x y _ _ h
    obtain ⟨hs, ht⟩ := encodeLevelsListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [hu, hs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem encodeLevelsAcc_inj_prefix (a₁ a₂ : Array Ix.Level) (t₁ t₂ : ByteList)
    (h : encodeLevelsAcc a₁ t₁ = encodeLevelsAcc a₂ t₂) :
    a₁.toList.map levelStripHash = a₂.toList.map levelStripHash ∧ t₁ = t₂ := by
  unfold encodeLevelsAcc at h
  obtain ⟨hlen, hr⟩ := encodeVarNat_inj_prefix a₁.toList.length a₂.toList.length _ _ h
  exact encodeLevelsListAcc_inj_prefix a₁.toList a₂.toList t₁ t₂ hlen hr

theorem encodeIxSubstringAcc_inj_prefix (a₁ a₂ : Ix.Substring) (t₁ t₂ : ByteList)
    (h : encodeIxSubstringAcc a₁ t₁ = encodeIxSubstringAcc a₂ t₂) :
    a₁ = a₂ ∧ t₁ = t₂ := by
  cases a₁ with | mk s₁ p₁ q₁ =>
  cases a₂ with | mk s₂ p₂ q₂ =>
  unfold encodeIxSubstringAcc at h
  dsimp only at h
  obtain ⟨hs, hr1⟩ := encodeStringAcc_inj_prefix s₁ s₂ _ _ h
  obtain ⟨h1, hr2⟩ := encodeVarNat_inj_prefix p₁ p₂ _ _ hr1
  obtain ⟨h2, ht⟩ := encodeVarNat_inj_prefix q₁ q₂ t₁ t₂ hr2
  exact ⟨by simp [hs, h1, h2], ht⟩

theorem encodeIxSourceInfoAcc_inj_prefix :
    ∀ (a₁ a₂ : Ix.SourceInfo) (t₁ t₂ : ByteList),
      encodeIxSourceInfoAcc a₁ t₁ = encodeIxSourceInfoAcc a₂ t₂ →
      a₁ = a₂ ∧ t₁ = t₂
  | .none, .none, _, _, h => by injection h with _ ht; exact ⟨rfl, ht⟩
  | .original l₁ lp₁ tr₁ tp₁, .original l₂ lp₂ tr₂ tp₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hl, hr1⟩ := encodeIxSubstringAcc_inj_prefix l₁ l₂ _ _ hr
    obtain ⟨hlp, hr2⟩ := encodeVarNat_inj_prefix lp₁ lp₂ _ _ hr1
    obtain ⟨htr, hr3⟩ := encodeIxSubstringAcc_inj_prefix tr₁ tr₂ _ _ hr2
    obtain ⟨htp, ht⟩ := encodeVarNat_inj_prefix tp₁ tp₂ t₁ t₂ hr3
    exact ⟨by simp [hl, hlp, htr, htp], ht⟩
  | .synthetic s₁ e₁ c₁, .synthetic s₂ e₂ c₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hs, hr1⟩ := encodeVarNat_inj_prefix s₁ s₂ _ _ hr
    obtain ⟨he, hr2⟩ := encodeVarNat_inj_prefix e₁ e₂ _ _ hr1
    obtain ⟨hc, ht⟩ := encodeBool_inj_prefix c₁ c₂ t₁ t₂ hr2
    exact ⟨by simp [hs, he, hc], ht⟩
  | .none, .original .., _, _, h | .none, .synthetic .., _, _, h
  | .original .., .none, _, _, h | .original .., .synthetic .., _, _, h
  | .synthetic .., .none, _, _, h | .synthetic .., .original .., _, _, h => by cases h

theorem encodeStringsListAcc_inj_prefix :
    ∀ (xs ys : List String) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeStringsListAcc xs t₁ = encodeStringsListAcc ys t₂ →
      xs = ys ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hs, hr⟩ := encodeStringAcc_inj_prefix x y _ _ h
    obtain ⟨hxs, ht⟩ := encodeStringsListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [hs, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem encodeIxPreresolvedAcc_inj_prefix :
    ∀ (p₁ p₂ : Ix.SyntaxPreresolved) (t₁ t₂ : ByteList),
      encodeIxPreresolvedAcc p₁ t₁ = encodeIxPreresolvedAcc p₂ t₂ →
      preresolvedStripHash p₁ = preresolvedStripHash p₂ ∧ t₁ = t₂
  | .namespace n₁, .namespace n₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [preresolvedStripHash, hn], ht⟩
  | .decl n₁ ⟨a₁⟩, .decl n₂ ⟨a₂⟩, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, hr1⟩ := encodeNameAcc_inj_prefix n₁ n₂ _ _ hr
    obtain ⟨hlen, hr2⟩ := encodeVarNat_inj_prefix a₁.length a₂.length _ _ hr1
    obtain ⟨ha, ht⟩ := encodeStringsListAcc_inj_prefix a₁ a₂ t₁ t₂ hlen hr2
    exact ⟨by simp [preresolvedStripHash, hn, ha], ht⟩
  | .namespace _, .decl .., _, _, h | .decl .., .namespace _, _, _, h => by cases h

theorem encodeIxPreresolvedListAcc_inj_prefix :
    ∀ (xs ys : List Ix.SyntaxPreresolved) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeIxPreresolvedListAcc xs t₁ = encodeIxPreresolvedListAcc ys t₂ →
      xs.map preresolvedStripHash = ys.map preresolvedStripHash ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hp, hr⟩ := encodeIxPreresolvedAcc_inj_prefix x y _ _ h
    obtain ⟨hxs, ht⟩ := encodeIxPreresolvedListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [hp, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

mutual
theorem encodeIxSyntaxAcc_inj_prefix :
    ∀ (s₁ s₂ : Ix.Syntax) (t₁ t₂ : ByteList),
      encodeIxSyntaxAcc s₁ t₁ = encodeIxSyntaxAcc s₂ t₂ →
      ixSyntaxStripHash s₁ = ixSyntaxStripHash s₂ ∧ t₁ = t₂
  | .missing, .missing, _, _, h => by injection h with _ ht; exact ⟨rfl, ht⟩
  | .node i₁ k₁ ⟨a₁⟩, .node i₂ k₂ ⟨a₂⟩, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hi, hr1⟩ := encodeIxSourceInfoAcc_inj_prefix i₁ i₂ _ _ hr
    obtain ⟨hk, hr2⟩ := encodeNameAcc_inj_prefix k₁ k₂ _ _ hr1
    obtain ⟨hlen, hr3⟩ := encodeVarNat_inj_prefix a₁.length a₂.length _ _ hr2
    obtain ⟨ha, ht⟩ := encodeIxSyntaxListAcc_inj_prefix a₁ a₂ t₁ t₂ hlen hr3
    exact ⟨by simp [ixSyntaxStripHash, hi, hk, ha], ht⟩
  | .atom i₁ v₁, .atom i₂ v₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hi, hr1⟩ := encodeIxSourceInfoAcc_inj_prefix i₁ i₂ _ _ hr
    obtain ⟨hv, ht⟩ := encodeStringAcc_inj_prefix v₁ v₂ t₁ t₂ hr1
    exact ⟨by simp [ixSyntaxStripHash, hi, hv], ht⟩
  | .ident i₁ r₁ v₁ p₁, .ident i₂ r₂ v₂ p₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hi, hr1⟩ := encodeIxSourceInfoAcc_inj_prefix i₁ i₂ _ _ hr
    obtain ⟨hrv, hr2⟩ := encodeIxSubstringAcc_inj_prefix r₁ r₂ _ _ hr1
    obtain ⟨hv, hr3⟩ := encodeNameAcc_inj_prefix v₁ v₂ _ _ hr2
    obtain ⟨hlen, hr4⟩ := encodeVarNat_inj_prefix p₁.toList.length p₂.toList.length _ _ hr3
    obtain ⟨hp, ht⟩ := encodeIxPreresolvedListAcc_inj_prefix p₁.toList p₂.toList t₁ t₂ hlen hr4
    exact ⟨by simp [ixSyntaxStripHash, hi, hrv, hv, hp], ht⟩
  | .missing, .node .., _, _, h | .missing, .atom .., _, _, h | .missing, .ident .., _, _, h
  | .node .., .missing, _, _, h | .node .., .atom .., _, _, h | .node .., .ident .., _, _, h
  | .atom .., .missing, _, _, h | .atom .., .node .., _, _, h | .atom .., .ident .., _, _, h
  | .ident .., .missing, _, _, h | .ident .., .node .., _, _, h | .ident .., .atom .., _, _, h => by cases h

theorem encodeIxSyntaxListAcc_inj_prefix :
    ∀ (xs ys : List Ix.Syntax) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeIxSyntaxListAcc xs t₁ = encodeIxSyntaxListAcc ys t₂ →
      ixSyntaxListStripHash xs = ixSyntaxListStripHash ys ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hs, hr⟩ := encodeIxSyntaxAcc_inj_prefix x y _ _ h
    obtain ⟨hxs, ht⟩ := encodeIxSyntaxListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [ixSyntaxListStripHash, hs, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen
end

theorem encodeDataValueAcc_inj_prefix (d₁ d₂ : Ix.DataValue) (t₁ t₂ : ByteList)
    (h : encodeDataValueAcc d₁ t₁ = encodeDataValueAcc d₂ t₂) :
    dataValueStripHash d₁ = dataValueStripHash d₂ ∧ t₁ = t₂ := by
  cases d₁ <;> cases d₂ <;> unfold encodeDataValueAcc at h
  case ofString.ofString s₁ s₂ =>
    injection h with _ hr
    obtain ⟨hs, ht⟩ := encodeStringAcc_inj_prefix s₁ s₂ t₁ t₂ hr
    exact ⟨by simp [dataValueStripHash, hs], ht⟩
  case ofBool.ofBool b₁ b₂ =>
    injection h with _ hr
    obtain ⟨hb, ht⟩ := encodeBool_inj_prefix b₁ b₂ t₁ t₂ hr
    exact ⟨by simp [dataValueStripHash, hb], ht⟩
  case ofName.ofName n₁ n₂ =>
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [dataValueStripHash, hn], ht⟩
  case ofNat.ofNat n₁ n₂ =>
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeVarNat_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [dataValueStripHash, hn], ht⟩
  case ofInt.ofInt i₁ i₂ =>
    cases i₁ <;> cases i₂ <;> dsimp only at h
    · injection h with _ hr; injection hr with _ hr1
      obtain ⟨hn, ht⟩ := encodeVarNat_inj_prefix _ _ t₁ t₂ hr1
      exact ⟨by simp [dataValueStripHash, hn], ht⟩
    · injection h with _ hr; cases hr
    · injection h with _ hr; cases hr
    · injection h with _ hr; injection hr with _ hr1
      obtain ⟨hn, ht⟩ := encodeVarNat_inj_prefix _ _ t₁ t₂ hr1
      exact ⟨by simp [dataValueStripHash, hn], ht⟩
  case ofSyntax.ofSyntax s₁ s₂ =>
    injection h with _ hr
    obtain ⟨hs, ht⟩ := encodeIxSyntaxAcc_inj_prefix s₁ s₂ t₁ t₂ hr
    exact ⟨by simp [dataValueStripHash, hs], ht⟩
  all_goals
    first
    | cases h
    | (rename_i x y; first | (cases x <;> cases h) | (cases y <;> cases h))

theorem encodeMDataListAcc_inj_prefix :
    ∀ (xs ys : List (Ix.Name × Ix.DataValue)) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeMDataListAcc xs t₁ = encodeMDataListAcc ys t₂ →
      xs.map (fun (n, v) => (nameStripHash n, dataValueStripHash v)) =
        ys.map (fun (n, v) => (nameStripHash n, dataValueStripHash v)) ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | (n₁, v₁) :: xs, (n₂, v₂) :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hn, hr1⟩ := encodeNameAcc_inj_prefix n₁ n₂ _ _ h
    obtain ⟨hv, hr2⟩ := encodeDataValueAcc_inj_prefix v₁ v₂ _ _ hr1
    obtain ⟨hxs, ht⟩ := encodeMDataListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr2
    exact ⟨by simp [hn, hv, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem encodeBinderInfoTag_inj {bi₁ bi₂ : Lean.BinderInfo}
    (h : encodeBinderInfoTag bi₁ = encodeBinderInfoTag bi₂) : bi₁ = bi₂ := by
  cases bi₁ <;> cases bi₂ <;> simp [encodeBinderInfoTag] at h <;> rfl

theorem encodeExprAcc_inj_prefix :
    ∀ (e₁ e₂ : Ix.Expr) (t₁ t₂ : ByteList),
      encodeExprAcc e₁ t₁ = encodeExprAcc e₂ t₂ →
      exprAlphaCanon e₁ = exprAlphaCanon e₂ ∧ t₁ = t₂
  | .bvar i₁ _, .bvar i₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hi, ht⟩ := encodeVarNat_inj_prefix i₁ i₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hi], ht⟩
  | .sort u₁ _, .sort u₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hu, ht⟩ := encodeLevelAcc_inj_prefix u₁ u₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hu], ht⟩
  | .const n₁ us₁ _, .const n₂ us₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, hr1⟩ := encodeNameAcc_inj_prefix n₁ n₂ _ _ hr
    obtain ⟨hus, ht⟩ := encodeLevelsAcc_inj_prefix us₁ us₂ t₁ t₂ hr1
    exact ⟨by simp [exprAlphaCanon, hn, hus], ht⟩
  | .app f₁ a₁ _, .app f₂ a₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hf, hr1⟩ := encodeExprAcc_inj_prefix f₁ f₂ _ _ hr
    obtain ⟨ha, ht⟩ := encodeExprAcc_inj_prefix a₁ a₂ t₁ t₂ hr1
    exact ⟨by simp [exprAlphaCanon, hf, ha], ht⟩
  | .lam _ a₁ b₁ bi₁ _, .lam _ a₂ b₂ bi₂ _, t₁, t₂, h => by
    injection h with _ hr
    injection hr with hbi hr1
    obtain ⟨ha, hr2⟩ := encodeExprAcc_inj_prefix a₁ a₂ _ _ hr1
    obtain ⟨hb, ht⟩ := encodeExprAcc_inj_prefix b₁ b₂ t₁ t₂ hr2
    exact ⟨by simp [exprAlphaCanon, ha, hb, encodeBinderInfoTag_inj hbi], ht⟩
  | .forallE _ a₁ b₁ bi₁ _, .forallE _ a₂ b₂ bi₂ _, t₁, t₂, h => by
    injection h with _ hr
    injection hr with hbi hr1
    obtain ⟨ha, hr2⟩ := encodeExprAcc_inj_prefix a₁ a₂ _ _ hr1
    obtain ⟨hb, ht⟩ := encodeExprAcc_inj_prefix b₁ b₂ t₁ t₂ hr2
    exact ⟨by simp [exprAlphaCanon, ha, hb, encodeBinderInfoTag_inj hbi], ht⟩
  | .letE _ ty₁ v₁ b₁ nd₁ _, .letE _ ty₂ v₂ b₂ nd₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hnd, hr1⟩ := encodeBool_inj_prefix nd₁ nd₂ _ _ hr
    obtain ⟨hty, hr2⟩ := encodeExprAcc_inj_prefix ty₁ ty₂ _ _ hr1
    obtain ⟨hv, hr3⟩ := encodeExprAcc_inj_prefix v₁ v₂ _ _ hr2
    obtain ⟨hb, ht⟩ := encodeExprAcc_inj_prefix b₁ b₂ t₁ t₂ hr3
    exact ⟨by simp [exprAlphaCanon, hnd, hty, hv, hb], ht⟩
  | .lit (.natVal n₁) _, .lit (.natVal n₂) _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeVarNat_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hn], ht⟩
  | .lit (.strVal s₁) _, .lit (.strVal s₂) _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hs, ht⟩ := encodeStringAcc_inj_prefix s₁ s₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hs], ht⟩
  | .mdata d₁ e₁ _, .mdata d₂ e₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hlen, hr1⟩ := encodeVarNat_inj_prefix d₁.toList.length d₂.toList.length _ _ hr
    obtain ⟨hd, hr2⟩ := encodeMDataListAcc_inj_prefix d₁.toList d₂.toList _ _ hlen hr1
    obtain ⟨he, ht⟩ := encodeExprAcc_inj_prefix e₁ e₂ t₁ t₂ hr2
    exact ⟨by simp [exprAlphaCanon, hd, he], ht⟩
  | .proj n₁ i₁ e₁ _, .proj n₂ i₂ e₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, hr1⟩ := encodeNameAcc_inj_prefix n₁ n₂ _ _ hr
    obtain ⟨hi, hr2⟩ := encodeVarNat_inj_prefix i₁ i₂ _ _ hr1
    obtain ⟨he, ht⟩ := encodeExprAcc_inj_prefix e₁ e₂ t₁ t₂ hr2
    exact ⟨by simp [exprAlphaCanon, hn, hi, he], ht⟩
  | .fvar n₁ _, .fvar n₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hn], ht⟩
  | .mvar n₁ _, .mvar n₂ _, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeNameAcc_inj_prefix n₁ n₂ t₁ t₂ hr
    exact ⟨by simp [exprAlphaCanon, hn], ht⟩
  | .bvar .., .sort .., _, _, h | .bvar .., .const .., _, _, h | .bvar .., .app .., _, _, h
  | .bvar .., .lam .., _, _, h | .bvar .., .forallE .., _, _, h | .bvar .., .letE .., _, _, h
  | .bvar .., .lit (.natVal _) _, _, _, h | .bvar .., .lit (.strVal _) _, _, _, h
  | .bvar .., .mdata .., _, _, h | .bvar .., .proj .., _, _, h | .bvar .., .fvar .., _, _, h | .bvar .., .mvar .., _, _, h
  | .sort .., .bvar .., _, _, h | .sort .., .const .., _, _, h | .sort .., .app .., _, _, h
  | .sort .., .lam .., _, _, h | .sort .., .forallE .., _, _, h | .sort .., .letE .., _, _, h
  | .sort .., .lit (.natVal _) _, _, _, h | .sort .., .lit (.strVal _) _, _, _, h
  | .sort .., .mdata .., _, _, h | .sort .., .proj .., _, _, h | .sort .., .fvar .., _, _, h | .sort .., .mvar .., _, _, h
  | .const .., .bvar .., _, _, h | .const .., .sort .., _, _, h | .const .., .app .., _, _, h
  | .const .., .lam .., _, _, h | .const .., .forallE .., _, _, h | .const .., .letE .., _, _, h
  | .const .., .lit (.natVal _) _, _, _, h | .const .., .lit (.strVal _) _, _, _, h
  | .const .., .mdata .., _, _, h | .const .., .proj .., _, _, h | .const .., .fvar .., _, _, h | .const .., .mvar .., _, _, h
  | .app .., .bvar .., _, _, h | .app .., .sort .., _, _, h | .app .., .const .., _, _, h
  | .app .., .lam .., _, _, h | .app .., .forallE .., _, _, h | .app .., .letE .., _, _, h
  | .app .., .lit (.natVal _) _, _, _, h | .app .., .lit (.strVal _) _, _, _, h
  | .app .., .mdata .., _, _, h | .app .., .proj .., _, _, h | .app .., .fvar .., _, _, h | .app .., .mvar .., _, _, h
  | .lam .., .bvar .., _, _, h | .lam .., .sort .., _, _, h | .lam .., .const .., _, _, h
  | .lam .., .app .., _, _, h | .lam .., .forallE .., _, _, h | .lam .., .letE .., _, _, h
  | .lam .., .lit (.natVal _) _, _, _, h | .lam .., .lit (.strVal _) _, _, _, h
  | .lam .., .mdata .., _, _, h | .lam .., .proj .., _, _, h | .lam .., .fvar .., _, _, h | .lam .., .mvar .., _, _, h
  | .forallE .., .bvar .., _, _, h | .forallE .., .sort .., _, _, h | .forallE .., .const .., _, _, h
  | .forallE .., .app .., _, _, h | .forallE .., .lam .., _, _, h | .forallE .., .letE .., _, _, h
  | .forallE .., .lit (.natVal _) _, _, _, h | .forallE .., .lit (.strVal _) _, _, _, h
  | .forallE .., .mdata .., _, _, h | .forallE .., .proj .., _, _, h | .forallE .., .fvar .., _, _, h | .forallE .., .mvar .., _, _, h
  | .letE .., .bvar .., _, _, h | .letE .., .sort .., _, _, h | .letE .., .const .., _, _, h
  | .letE .., .app .., _, _, h | .letE .., .lam .., _, _, h | .letE .., .forallE .., _, _, h
  | .letE .., .lit (.natVal _) _, _, _, h | .letE .., .lit (.strVal _) _, _, _, h
  | .letE .., .mdata .., _, _, h | .letE .., .proj .., _, _, h | .letE .., .fvar .., _, _, h | .letE .., .mvar .., _, _, h
  | .lit (.natVal _) _, .bvar .., _, _, h | .lit (.natVal _) _, .sort .., _, _, h | .lit (.natVal _) _, .const .., _, _, h
  | .lit (.natVal _) _, .app .., _, _, h | .lit (.natVal _) _, .lam .., _, _, h | .lit (.natVal _) _, .forallE .., _, _, h
  | .lit (.natVal _) _, .letE .., _, _, h | .lit (.natVal _) _, .lit (.strVal _) _, _, _, h
  | .lit (.natVal _) _, .mdata .., _, _, h | .lit (.natVal _) _, .proj .., _, _, h | .lit (.natVal _) _, .fvar .., _, _, h | .lit (.natVal _) _, .mvar .., _, _, h
  | .lit (.strVal _) _, .bvar .., _, _, h | .lit (.strVal _) _, .sort .., _, _, h | .lit (.strVal _) _, .const .., _, _, h
  | .lit (.strVal _) _, .app .., _, _, h | .lit (.strVal _) _, .lam .., _, _, h | .lit (.strVal _) _, .forallE .., _, _, h
  | .lit (.strVal _) _, .letE .., _, _, h | .lit (.strVal _) _, .lit (.natVal _) _, _, _, h
  | .lit (.strVal _) _, .mdata .., _, _, h | .lit (.strVal _) _, .proj .., _, _, h | .lit (.strVal _) _, .fvar .., _, _, h | .lit (.strVal _) _, .mvar .., _, _, h
  | .mdata .., .bvar .., _, _, h | .mdata .., .sort .., _, _, h | .mdata .., .const .., _, _, h
  | .mdata .., .app .., _, _, h | .mdata .., .lam .., _, _, h | .mdata .., .forallE .., _, _, h
  | .mdata .., .letE .., _, _, h | .mdata .., .lit (.natVal _) _, _, _, h | .mdata .., .lit (.strVal _) _, _, _, h
  | .mdata .., .proj .., _, _, h | .mdata .., .fvar .., _, _, h | .mdata .., .mvar .., _, _, h
  | .proj .., .bvar .., _, _, h | .proj .., .sort .., _, _, h | .proj .., .const .., _, _, h
  | .proj .., .app .., _, _, h | .proj .., .lam .., _, _, h | .proj .., .forallE .., _, _, h
  | .proj .., .letE .., _, _, h | .proj .., .lit (.natVal _) _, _, _, h | .proj .., .lit (.strVal _) _, _, _, h
  | .proj .., .mdata .., _, _, h | .proj .., .fvar .., _, _, h | .proj .., .mvar .., _, _, h
  | .fvar .., .bvar .., _, _, h | .fvar .., .sort .., _, _, h | .fvar .., .const .., _, _, h
  | .fvar .., .app .., _, _, h | .fvar .., .lam .., _, _, h | .fvar .., .forallE .., _, _, h
  | .fvar .., .letE .., _, _, h | .fvar .., .lit (.natVal _) _, _, _, h | .fvar .., .lit (.strVal _) _, _, _, h
  | .fvar .., .mdata .., _, _, h | .fvar .., .proj .., _, _, h | .fvar .., .mvar .., _, _, h
  | .mvar .., .bvar .., _, _, h | .mvar .., .sort .., _, _, h | .mvar .., .const .., _, _, h
  | .mvar .., .app .., _, _, h | .mvar .., .lam .., _, _, h | .mvar .., .forallE .., _, _, h
  | .mvar .., .letE .., _, _, h | .mvar .., .lit (.natVal _) _, _, _, h | .mvar .., .lit (.strVal _) _, _, _, h
  | .mvar .., .mdata .., _, _, h | .mvar .., .proj .., _, _, h | .mvar .., .fvar .., _, _, h => by
    cases h

theorem encodeHintsAcc_inj_prefix :
    ∀ (h₁ h₂ : Lean.ReducibilityHints) (t₁ t₂ : ByteList),
      encodeHintsAcc h₁ t₁ = encodeHintsAcc h₂ t₂ → h₁ = h₂ ∧ t₁ = t₂
  | .opaque, .opaque, _, _, h => by injection h with _ ht; exact ⟨rfl, ht⟩
  | .abbrev, .abbrev, _, _, h => by injection h with _ ht; exact ⟨rfl, ht⟩
  | .regular n₁, .regular n₂, t₁, t₂, h => by
    injection h with _ hr
    obtain ⟨hn, ht⟩ := encodeVarNat_inj_prefix n₁.toNat n₂.toNat t₁ t₂ hr
    have hu : n₁ = n₂ := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    exact ⟨by simp [hu], ht⟩
  | .opaque, .abbrev, _, _, h | .opaque, .regular _, _, _, h
  | .abbrev, .opaque, _, _, h | .abbrev, .regular _, _, _, h
  | .regular _, .opaque, _, _, h | .regular _, .abbrev, _, _, h => by cases h

theorem encodeSafetyByte_inj {s₁ s₂ : Lean.DefinitionSafety}
    (h : encodeSafetyByte s₁ = encodeSafetyByte s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [encodeSafetyByte] at h <;> rfl

theorem encodeRulesListAcc_inj_prefix :
    ∀ (xs ys : List Ix.RecursorRule) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeRulesListAcc xs t₁ = encodeRulesListAcc ys t₂ →
      xs.map recursorRuleAlphaCanon = ys.map recursorRuleAlphaCanon ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hc, hr1⟩ := encodeNameAcc_inj_prefix x.ctor y.ctor _ _ h
    obtain ⟨hf, hr2⟩ := encodeVarNat_inj_prefix x.nfields y.nfields _ _ hr1
    obtain ⟨he, hr3⟩ := encodeExprAcc_inj_prefix x.rhs y.rhs _ _ hr2
    obtain ⟨hxs, ht⟩ := encodeRulesListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr3
    exact ⟨by simp [recursorRuleAlphaCanon, hc, hf, he, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem encodeRulesAcc_inj_prefix (a₁ a₂ : Array Ix.RecursorRule) (t₁ t₂ : ByteList)
    (h : encodeRulesAcc a₁ t₁ = encodeRulesAcc a₂ t₂) :
    a₁.toList.map recursorRuleAlphaCanon = a₂.toList.map recursorRuleAlphaCanon ∧ t₁ = t₂ := by
  unfold encodeRulesAcc at h
  obtain ⟨hlen, hr⟩ := encodeVarNat_inj_prefix a₁.toList.length a₂.toList.length _ _ h
  exact encodeRulesListAcc_inj_prefix a₁.toList a₂.toList t₁ t₂ hlen hr

theorem encodeConstValAcc_inj_prefix (c₁ c₂ : Ix.ConstantVal) (t₁ t₂ : ByteList)
    (h : encodeConstValAcc c₁ t₁ = encodeConstValAcc c₂ t₂) :
    constValAlphaCanon c₁ = constValAlphaCanon c₂ ∧ t₁ = t₂ := by
  unfold encodeConstValAcc at h
  obtain ⟨hn, hr1⟩ := encodeNameAcc_inj_prefix c₁.name c₂.name _ _ h
  obtain ⟨hl, hr2⟩ := encodeNamesAcc_inj_prefix c₁.levelParams c₂.levelParams _ _ hr1
  obtain ⟨he, ht⟩ := encodeExprAcc_inj_prefix c₁.type c₂.type t₁ t₂ hr2
  exact ⟨by simp [constValAlphaCanon, hn, hl, he], ht⟩

theorem encodeConstantAcc_inj_prefix (c₁ c₂ : Ix.ConstantInfo) (t₁ t₂ : ByteList)
    (h : encodeConstantAcc c₁ t₁ = encodeConstantAcc c₂ t₂) :
    constantInfoAlphaCanon c₁ = constantInfoAlphaCanon c₂ ∧ t₁ = t₂ := by
  cases c₁ <;> cases c₂ <;> unfold encodeConstantAcc at h
  case axiomInfo.axiomInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hu, ht⟩ := encodeBool_inj_prefix v₁.isUnsafe v₂.isUnsafe t₁ t₂ hr1
    exact ⟨by simp [constantInfoAlphaCanon, hc, hu], ht⟩
  case defnInfo.defnInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hv, hr2⟩ := encodeExprAcc_inj_prefix v₁.value v₂.value _ _ hr1
    obtain ⟨hh, hr3⟩ := encodeHintsAcc_inj_prefix v₁.hints v₂.hints _ _ hr2
    injection hr3 with hs hr4
    obtain ⟨ha, ht⟩ := encodeNamesAcc_inj_prefix v₁.all v₂.all t₁ t₂ hr4
    exact ⟨by simp [constantInfoAlphaCanon, hc, hv, hh, encodeSafetyByte_inj hs, ha], ht⟩
  case thmInfo.thmInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hv, hr2⟩ := encodeExprAcc_inj_prefix v₁.value v₂.value _ _ hr1
    obtain ⟨ha, ht⟩ := encodeNamesAcc_inj_prefix v₁.all v₂.all t₁ t₂ hr2
    exact ⟨by simp [constantInfoAlphaCanon, hc, hv, ha], ht⟩
  case opaqueInfo.opaqueInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hv, hr2⟩ := encodeExprAcc_inj_prefix v₁.value v₂.value _ _ hr1
    obtain ⟨hu, hr3⟩ := encodeBool_inj_prefix v₁.isUnsafe v₂.isUnsafe _ _ hr2
    obtain ⟨ha, ht⟩ := encodeNamesAcc_inj_prefix v₁.all v₂.all t₁ t₂ hr3
    exact ⟨by simp [constantInfoAlphaCanon, hc, hv, hu, ha], ht⟩
  case quotInfo.quotInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    injection hr1 with hk ht
    have hkeq : v₁.kind = v₂.kind := by
      cases hk1 : v₁.kind <;> cases hk2 : v₂.kind <;> rw [hk1, hk2] at hk <;> first | rfl | cases hk
    exact ⟨by simp [constantInfoAlphaCanon, hc, hkeq], ht⟩
  case inductInfo.inductInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hnp, hr2⟩ := encodeVarNat_inj_prefix v₁.numParams v₂.numParams _ _ hr1
    obtain ⟨hni, hr3⟩ := encodeVarNat_inj_prefix v₁.numIndices v₂.numIndices _ _ hr2
    obtain ⟨ha, hr4⟩ := encodeNamesAcc_inj_prefix v₁.all v₂.all _ _ hr3
    obtain ⟨hct, hr5⟩ := encodeNamesAcc_inj_prefix v₁.ctors v₂.ctors _ _ hr4
    obtain ⟨hnn, hr6⟩ := encodeVarNat_inj_prefix v₁.numNested v₂.numNested _ _ hr5
    obtain ⟨hir, hr7⟩ := encodeBool_inj_prefix v₁.isRec v₂.isRec _ _ hr6
    obtain ⟨hiu, hr8⟩ := encodeBool_inj_prefix v₁.isUnsafe v₂.isUnsafe _ _ hr7
    obtain ⟨hix, ht⟩ := encodeBool_inj_prefix v₁.isReflexive v₂.isReflexive t₁ t₂ hr8
    exact ⟨by simp [constantInfoAlphaCanon, hc, hnp, hni, ha, hct, hnn, hir, hiu, hix], ht⟩
  case ctorInfo.ctorInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨hi, hr2⟩ := encodeNameAcc_inj_prefix v₁.induct v₂.induct _ _ hr1
    obtain ⟨hcx, hr3⟩ := encodeVarNat_inj_prefix v₁.cidx v₂.cidx _ _ hr2
    obtain ⟨hnp, hr4⟩ := encodeVarNat_inj_prefix v₁.numParams v₂.numParams _ _ hr3
    obtain ⟨hnf, hr5⟩ := encodeVarNat_inj_prefix v₁.numFields v₂.numFields _ _ hr4
    obtain ⟨hiu, ht⟩ := encodeBool_inj_prefix v₁.isUnsafe v₂.isUnsafe t₁ t₂ hr5
    exact ⟨by simp [constantInfoAlphaCanon, hc, hi, hcx, hnp, hnf, hiu], ht⟩
  case recInfo.recInfo v₁ v₂ =>
    injection h with _ hr
    obtain ⟨hc, hr1⟩ := encodeConstValAcc_inj_prefix v₁.cnst v₂.cnst _ _ hr
    obtain ⟨ha, hr2⟩ := encodeNamesAcc_inj_prefix v₁.all v₂.all _ _ hr1
    obtain ⟨hnp, hr3⟩ := encodeVarNat_inj_prefix v₁.numParams v₂.numParams _ _ hr2
    obtain ⟨hni, hr4⟩ := encodeVarNat_inj_prefix v₁.numIndices v₂.numIndices _ _ hr3
    obtain ⟨hnm, hr5⟩ := encodeVarNat_inj_prefix v₁.numMotives v₂.numMotives _ _ hr4
    obtain ⟨hnr, hr6⟩ := encodeVarNat_inj_prefix v₁.numMinors v₂.numMinors _ _ hr5
    obtain ⟨hrl, hr7⟩ := encodeRulesAcc_inj_prefix v₁.rules v₂.rules _ _ hr6
    obtain ⟨hk, hr8⟩ := encodeBool_inj_prefix v₁.k v₂.k _ _ hr7
    obtain ⟨hiu, ht⟩ := encodeBool_inj_prefix v₁.isUnsafe v₂.isUnsafe t₁ t₂ hr8
    exact ⟨by simp [constantInfoAlphaCanon, hc, ha, hnp, hni, hnm, hnr, hrl, hk, hiu], ht⟩
  all_goals cases h

theorem encodeConstListAcc_inj_prefix :
    ∀ (xs ys : List Ix.ConstantInfo) (t₁ t₂ : ByteList),
      xs.length = ys.length →
      encodeConstListAcc xs t₁ = encodeConstListAcc ys t₂ →
      xs.map constantInfoAlphaCanon = ys.map constantInfoAlphaCanon ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | x :: xs, y :: ys, t₁, t₂, hlen, h => by
    obtain ⟨hc, hr⟩ := encodeConstantAcc_inj_prefix x y _ _ h
    obtain ⟨hxs, ht⟩ := encodeConstListAcc_inj_prefix xs ys t₁ t₂ (by simp at hlen; exact hlen) hr
    exact ⟨by simp [hc, hxs], ht⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

/-- **Injectivity of `encodeAlphaEnv`:** two `IxElabEnv`s with identical wire bytes have
    identical alpha-canonical sorted constant sequences (0 `sorry`, standard axioms). -/
theorem encodeAlphaEnv_injective (e₁ e₂ : IxElabEnv)
    (h : encodeAlphaEnv e₁ = encodeAlphaEnv e₂) :
    (envSortedConsts e₁).map constantInfoAlphaCanon =
      (envSortedConsts e₂).map constantInfoAlphaCanon := by
  unfold encodeAlphaEnv at h
  injection h with _ hr
  obtain ⟨hlen, hrest⟩ :=
    encodeVarNat_inj_prefix (envSortedConsts e₁).length (envSortedConsts e₂).length _ _ hr
  exact (encodeConstListAcc_inj_prefix _ _ .nil .nil hlen hrest).1

end Ix.Frontend.Circuit.Wire

end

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

/-- Encode a `Nat` using LEB128-like base-128 varint (7 bits/byte) prepended to `tail`. -/
def encodeVarNatFuel : Nat → Nat → ByteList → ByteList
  | 0, n, tail => .cons (Nat.mod n 128) tail
  | k + 1, n, tail =>
    if Nat.blt n 128 then
      .cons (unboxByte n) tail
    else
      .cons (Nat.add 128 (Nat.mod n 128)) (encodeVarNatFuel k (Nat.div n 128) tail)

def encodeVarNat (n : Nat) (tail : ByteList) : ByteList :=
  encodeVarNatFuel 16 n tail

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
    so Ixon assigns it a distinct content address and `decodeVarNatFuel`'s recursive
    `mult * 128` `BigNat` upgrade never propagates into `ParseU32` / `DigestWords`. -/
structure ParseNatRes where
  val  : Nat
  ok   : Bool
  rest : ByteList

def decodeVarNatFuel : Nat → Nat → Nat → ByteList → ParseNatRes
  | 0, _, _, s => { ok := false, val := 0, rest := s }
  | k + 1, acc, mult, .cons b rest =>
    if Nat.blt b 128 then
      { ok := true, val := Nat.add acc (Nat.mul b mult), rest }
    else
      let lo := Nat.sub b 128
      decodeVarNatFuel k (Nat.add acc (Nat.mul lo mult)) (Nat.mul mult 128) rest
  | _ + 1, _, _, .nil => { ok := false, val := 0, rest := .nil }

structure ParseSymRes where
  ok   : Bool
  val  : Sym
  rest : ByteList

def decodeSymCharsRev : Nat → ByteList → Sym → ParseSymRes
  | 0, s, revAcc => { ok := true, val := Sym.reverse revAcc, rest := s }
  | n + 1, .cons b0 rest0, revAcc =>
    if Nat.blt b0 128 then
      decodeSymCharsRev n rest0 (.cons b0 revAcc)
    else if Nat.blt b0 224 then
      match rest0 with
      | .cons b1 rest1 => decodeSymCharsRev n rest1 (.cons b1 (.cons b0 revAcc))
      | .nil => { ok := false, val := .nil, rest := .nil }
    else if Nat.blt b0 240 then
      match rest0 with
      | .cons b1 (.cons b2 rest2) =>
        decodeSymCharsRev n rest2 (.cons b2 (.cons b1 (.cons b0 revAcc)))
      | _ => { ok := false, val := .nil, rest := .nil }
    else
      match rest0 with
      | .cons b1 (.cons b2 (.cons b3 rest3)) =>
        decodeSymCharsRev n rest3 (.cons b3 (.cons b2 (.cons b1 (.cons b0 revAcc))))
      | _ => { ok := false, val := .nil, rest := .nil }
  | _ + 1, .nil, _ => { ok := false, val := .nil, rest := .nil }

def decodeSym (s : ByteList) : ParseSymRes :=
  let lenRes := decodeVarNatFuel 16 0 1 s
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
        let nRes := decodeVarNatFuel 16 0 1 pRes.rest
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
        let nRes := decodeVarNatFuel 16 0 1 kRes.rest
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

def encodeDataValueAcc : Ix.DataValue → ByteList → ByteList
  | .ofString s, tail => .cons 0 (encodeStringAcc s tail)
  | .ofBool b, tail => .cons 1 (encodeBool b tail)
  | .ofName n, tail => .cons 2 (encodeNameAcc n tail)
  | .ofNat n, tail => .cons 3 (encodeVarNat n tail)
  | .ofInt i, tail =>
    match i with
    | .ofNat n => .cons 4 (.cons 0 (encodeVarNat n tail))
    | .negSucc n => .cons 4 (.cons 1 (encodeVarNat n tail))
  | .ofSyntax _, tail => .cons 5 tail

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

def encodeExportsListAcc : List (Ix.Name × Ix.ConstantInfo) → ByteList → ByteList
  | [], tail => tail
  | (nm, ci) :: rest, tail =>
    let cDig := blake3HashWords (encodeConstantAcc ci .nil)
    encodeNameAcc nm (encodeDigestWordsAcc cDig (encodeExportsListAcc rest tail))

def hashExportsWords (env : IxElabEnv) : DigestWords :=
  let entries := nameMapToListAcc env.consts []
  blake3HashWords (.cons 0x45 (encodeVarNat entries.length (encodeExportsListAcc entries .nil)))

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

end Ix.Frontend.Circuit.Wire

end

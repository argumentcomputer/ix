import IxCK.Address.Core

/-! # Pure First-Order Wire Primitives & Claim/TagN Decoders (`IxCCAiur.IxVM.Wire`)

Pure, total, Mathlib-free Lean 4 wire foundation for the single-source `IxCK` →
`IxVM::verify_claim` circuit compiled via `IxCCAiur`:

* **Monomorphic unboxed ADTs**: `ByteList`, `NatList`, `DigestWords` (matching
  `IxVM::verify_claim`'s 8 flat Goldilocks `Field` inputs = LE `u32` words of
  `BLAKE3(claim_bytes)`), and first-order parse-result structs (`ParseU8`,
  `ParseNat`, `ParseBytes`, `ParseTagN`, `ParseAddr`, `ClaimHeader`) — zero
  `EStateM`/`GetM` closure dispatchers, zero `Std.HashMap`/`Std.HashSet`, zero
  `USize`, zero `Nat` literals `≥ 2^56`.
* **Direct `Address` bridge**: converts `DigestWords` / `ByteList` into
  `IxCK`'s `Address` (`Address.mk (ByteArray.mk (Array.mk ...))`) using pure
  inductive constructors only.
* **Exact Ixon v5 `TagN` (`f ∈ {0, 2, 4}`) and `IxVM` Claim header decoding**:
  matches `IxCK/Ixon/Codec.lean` (`getTagN`) and `IxVM/IxVM/Source/KernelClaim.lean`
  (`run_claim`) byte-for-byte, including single-byte variant validation and
  variant `9` rejection.
* **Pure hygiene**: imports ONLY `IxCK.Address.Core` (zero `Ix.Compile.CircuitContract`,
  zero `Aiur`, zero `Mathlib`, zero `IxCC`), strictly structural recursion, zero
  `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Wire

/-! ## Section 1: Monomorphic Core ADTs -/

/-- Canonical byte list (`Bytes::Stream = Lists::List<UInt8::U8>`). Each byte is `< 256`. -/
inductive ByteList where
  | nil
  | cons (byte : Nat) (rest : ByteList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Monomorphic list of natural numbers. -/
inductive NatList where
  | nil
  | cons (head : Nat) (tail : NatList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- 8 little-endian 32-bit words representing a 32-byte BLAKE3 digest,
matching the 8 flat `Field` public inputs of `IxVM::verify_claim`. -/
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

/-! ## Section 2: ByteList & DigestWords Conversions -/

/-- Prepend the 4 little-endian bytes of a 32-bit word `w` onto `rest`. -/
def prependWordLE (w : Nat) (rest : ByteList) : ByteList :=
  let b0 := w % 256
  let q1 := w / 256
  let b1 := q1 % 256
  let q2 := q1 / 256
  let b2 := q2 % 256
  let b3 := (q2 / 256) % 256
  .cons b0 (.cons b1 (.cons b2 (.cons b3 rest)))

/-- Expand 8 little-endian 32-bit digest words into a 32-byte `ByteList`. -/
def byteListOfWords (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  prependWordLE d0 <|
  prependWordLE d1 <|
  prependWordLE d2 <|
  prependWordLE d3 <|
  prependWordLE d4 <|
  prependWordLE d5 <|
  prependWordLE d6 <|
  prependWordLE d7 .nil

/-- Pack 4 little-endian bytes into one 32-bit `Nat` word. -/
def packWordLE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * b3))

/-- Result of consuming 4 bytes as one little-endian 32-bit word. -/
structure PopWordLE where
  ok : Bool
  word : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume 4 little-endian bytes from a `ByteList`. -/
def popWordLE : ByteList → PopWordLE
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := true, word := packWordLE b0 b1 b2 b3, rest := rest }
  | s => { ok := false, word := 0, rest := s }

/-- Pack a 32-byte `ByteList` into 8 little-endian 32-bit words (returning
`none` if fewer than 32 bytes remain). -/
def packDigestBytes? (bs : ByteList) : Option DigestWords :=
  let p0 := popWordLE bs
  let p1 := popWordLE p0.rest
  let p2 := popWordLE p1.rest
  let p3 := popWordLE p2.rest
  let p4 := popWordLE p3.rest
  let p5 := popWordLE p4.rest
  let p6 := popWordLE p5.rest
  let p7 := popWordLE p6.rest
  if p0.ok && p1.ok && p2.ok && p3.ok && p4.ok && p5.ok && p6.ok && p7.ok then
    some {
      w0 := p0.word, w1 := p1.word, w2 := p2.word, w3 := p3.word
      w4 := p4.word, w5 := p5.word, w6 := p6.word, w7 := p7.word
    }
  else
    none

/-- Exact equality on `DigestWords` (direct `Nat.beq`, zero `BEq` closures). -/
def digestWordsEq (a b : DigestWords) : Bool :=
  Nat.beq a.w0 b.w0 && Nat.beq a.w1 b.w1 && Nat.beq a.w2 b.w2 && Nat.beq a.w3 b.w3 &&
  Nat.beq a.w4 b.w4 && Nat.beq a.w5 b.w5 && Nat.beq a.w6 b.w6 && Nat.beq a.w7 b.w7

/-- Exact structural equality on `ByteList` (nested 1-arg `match`, zero `match_1` wildcard closures). -/
def byteListEq (xs ys : ByteList) : Bool :=
  match xs with
  | .nil =>
    match ys with
    | .nil => true
    | .cons _ _ => false
  | .cons a as =>
    match ys with
    | .nil => false
    | .cons b bs =>
      match Nat.beq a b with
      | true => byteListEq as bs
      | false => false

/-- Length of a `ByteList`. -/
def byteListLen : ByteList → Nat
  | .nil => 0
  | .cons _ rest => Nat.succ (byteListLen rest)

/-- Append two `ByteList`s. -/
def byteListAppend : ByteList → ByteList → ByteList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (byteListAppend xs ys)

/-- Reverse-append helper for `ByteList`. -/
def byteListRevAppend : ByteList → ByteList → ByteList
  | .nil, acc => acc
  | .cons x xs, acc => byteListRevAppend xs (.cons x acc)

/-- Reverse a `ByteList`. -/
def byteListReverse (xs : ByteList) : ByteList :=
  byteListRevAppend xs .nil

/-- Convert a `ByteList` into a `List UInt8` via `UInt8.ofNat`. -/
def byteListToUInt8List : ByteList → List UInt8
  | .nil => []
  | .cons b rest => UInt8.ofNat b :: byteListToUInt8List rest

/-- Convert a `List UInt8` into a `ByteList` via `UInt8.toNat`. -/
def byteListOfUInt8List : List UInt8 → ByteList
  | [] => .nil
  | b :: rest => .cons b.toNat (byteListOfUInt8List rest)

/-- Build a `ByteArray` directly from a `ByteList` without `push` or `USize`. -/
def byteArrayOfByteList (bs : ByteList) : ByteArray :=
  ByteArray.mk (Array.mk (byteListToUInt8List bs))

/-- Convert a `ByteArray` to a `ByteList`. -/
def byteListOfByteArray (ba : ByteArray) : ByteList :=
  byteListOfUInt8List ba.data.toList

/-- Build an `IxCK` 32-byte `Address` from a `ByteList`. -/
def addressOfByteList (bs : ByteList) : Address :=
  ⟨byteArrayOfByteList bs⟩

/-- Build an `IxCK` 32-byte `Address` from 8 little-endian 32-bit digest words. -/
def addressOfWords (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Address :=
  addressOfByteList (byteListOfWords d0 d1 d2 d3 d4 d5 d6 d7)

/-- Convert an `IxCK` `Address` into a `ByteList`. -/
def byteListOfAddress (a : Address) : ByteList :=
  byteListOfByteArray a.hash

/-- Build a `ByteList` from a `List Nat` (for fixtures and `#guard` tests). -/
def byteListOfNatList : List Nat → ByteList
  | [] => .nil
  | b :: rest => .cons b (byteListOfNatList rest)

/-! ## Section 3: First-Order Binary & Ixon v5 `TagN` Decoders -/

/-- Monomorphic parse result for one byte. -/
structure ParseU8 where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for a bounded byte slice. -/
structure ParseBytes where
  ok : Bool
  bytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for a 32-byte address (`ByteList` of length 32). -/
structure ParseAddr where
  ok : Bool
  addrBytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for an Ixon v5 `TagN` integer split into two
32-bit halves (`lo32 < 2^32`, `hi32 < 2^32`) so no intermediate exceeds `2^56`. -/
structure ParseTagN where
  ok : Bool
  flag : Nat
  lo32 : Nat
  hi32 : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume one byte from a `ByteList`. -/
def parseU8 : ByteList → ParseU8
  | .cons b rest => { ok := true, val := b, rest := rest }
  | .nil => { ok := false, val := 0, rest := .nil }

/-- Internal structural accumulator for `parseBytesN`. -/
def parseBytesNAux (acc : ByteList) : Nat → ByteList → ParseBytes
  | 0, s => { ok := true, bytes := byteListReverse acc, rest := s }
  | n + 1, .cons b rest => parseBytesNAux (.cons b acc) n rest
  | _ + 1, .nil => { ok := false, bytes := .nil, rest := .nil }

/-- Consume exactly `n` bytes from a `ByteList`. -/
def parseBytesN (n : Nat) (s : ByteList) : ParseBytes :=
  parseBytesNAux .nil n s

/-- Consume a 32-byte address as a `ByteList`. -/
def parseAddrBytes (s : ByteList) : ParseAddr :=
  let r := parseBytesN 32 s
  { ok := r.ok, addrBytes := r.bytes, rest := r.rest }

/-- `2^32`, strictly below the `2^56` scalar bound. -/
def two32 : Nat := 4294967296

/-- Add a small `Nat` offset `off` (split as `offHi * 2^32 + offLo`) to a
64-bit `(hi32, lo32)` pair, rejecting overflow at `2^64`. -/
def addU64Split (offHi offLo hi32 lo32 : Nat) : Bool × Nat × Nat :=
  let sumLo := offLo + lo32
  let carry := sumLo / two32
  let outLo := sumLo % two32
  let sumHi := offHi + hi32 + carry
  if sumHi < two32 then (true, sumHi, outLo) else (false, 0, 0)

/-- Read `k` little-endian bytes (`k ∈ {2, 3, 4}`) into one `Nat < 2^32`. -/
def parseU32TrimmedLE : Nat → ByteList → ParseU8
  | 2, .cons b0 (.cons b1 rest) =>
    { ok := true, val := b0 + 256 * b1, rest := rest }
  | 3, .cons b0 (.cons b1 (.cons b2 rest)) =>
    { ok := true, val := b0 + 256 * (b1 + 256 * b2), rest := rest }
  | 4, .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := true, val := packWordLE b0 b1 b2 b3, rest := rest }
  | _, s => { ok := false, val := 0, rest := s }

/-- Decode multi-byte TagN rungs (`c ∈ {0, 1, 2, 3}`) for fixed rung ends
`(r2, r3, r4, r5Lo)` where `r5 = 1 * 2^32 + r5Lo` (`IxCK/Ixon/Codec.lean:163-165`). -/
def parseTagNWide (flag c r2 r3 r4 r5Lo : Nat) (s : ByteList) : ParseTagN :=
  match c with
  | 0 =>
    let x := parseU32TrimmedLE 2 s
    match x.ok with
    | true =>
      let (ok, hi, lo) := addU64Split 0 r2 0 x.val
      { ok := ok, flag := flag, lo32 := lo, hi32 := hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 1 =>
    let x := parseU32TrimmedLE 3 s
    match x.ok with
    | true =>
      let (ok, hi, lo) := addU64Split 0 r3 0 x.val
      { ok := ok, flag := flag, lo32 := lo, hi32 := hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 2 =>
    let x := parseU32TrimmedLE 4 s
    match x.ok with
    | true =>
      let (ok, hi, lo) := addU64Split 0 r4 0 x.val
      { ok := ok, flag := flag, lo32 := lo, hi32 := hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 3 =>
    let pLo := popWordLE s
    match pLo.ok with
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
    | true =>
      let pHi := popWordLE pLo.rest
      match pHi.ok with
      | true =>
        let (ok, hi, lo) := addU64Split 1 r5Lo pHi.word pLo.word
        { ok := ok, flag := flag, lo32 := lo, hi32 := hi, rest := pHi.rest }
      | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | _ => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }

/-- First-order Ixon v5 `TagN(0)` decoder (`f = 0`: counts and indices).
Rungs: `R1=128, R2=16512, R3=82048, R4=16859264, R5=2^32+16859264`. -/
def parseTagN0 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    if b < 128 then
      { ok := true, flag := 0, lo32 := b, hi32 := 0, rest := rest }
    else if b < 192 then
      match rest with
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
      | .cons lo rest2 =>
        { ok := true, flag := 0, lo32 := 128 + (b - 128) * 256 + lo, hi32 := 0, rest := rest2 }
    else
      parseTagNWide 0 (b - 192) 16512 82048 16859264 16859264 rest

/-- First-order Ixon v5 `TagN(2)` decoder (`f = 2`: universe terms).
Rungs: `R1=32, R2=4128, R3=69664, R4=16846880, R5=2^32+16846880`. -/
def parseTagN2 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    let flag := b / 64
    let p := b % 64
    if p < 32 then
      { ok := true, flag := flag, lo32 := p, hi32 := 0, rest := rest }
    else if p < 48 then
      match rest with
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
      | .cons lo rest2 =>
        { ok := true, flag := flag, lo32 := 32 + (p - 32) * 256 + lo, hi32 := 0, rest := rest2 }
    else
      parseTagNWide flag (p - 48) 4128 69664 16846880 16846880 rest

/-- First-order Ixon v5 `TagN(4)` decoder (`f = 4`: expressions, constants, claims).
Rungs: `R1=8, R2=1032, R3=66568, R4=16843784, R5=2^32+16843784`. -/
def parseTagN4 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    let flag := b / 16
    let p := b % 16
    if p < 8 then
      { ok := true, flag := flag, lo32 := p, hi32 := 0, rest := rest }
    else if p < 12 then
      match rest with
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
      | .cons lo rest2 =>
        { ok := true, flag := flag, lo32 := 8 + (p - 8) * 256 + lo, hi32 := 0, rest := rest2 }
    else
      parseTagNWide flag (p - 12) 1032 66568 16843784 16843784 rest

/-! ## Section 4: Exact `IxVM` Claim Header Decoder (`run_claim`) -/

/-- Claim variants recognized by `IxVM::verify_claim` (`KernelClaim.lean:1887-1959`). -/
inductive ClaimKind where
  | eval       -- variant 3
  | check      -- variant 4
  | checkEnv   -- variant 5
  | reveal     -- variant 6
  | contains   -- variant 7
  | retired    -- variant 9 (resource-v1: always rejected)
  | binding    -- variant 10
  | unknown
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decoded header of an Ixon Claim object. -/
structure ClaimHeader where
  ok : Bool
  kind : ClaimKind
  validator : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Classify a single-byte claim variant tag. -/
def claimKindOfVariant : Nat → ClaimKind
  | 3 => .eval
  | 4 => .check
  | 5 => .checkEnv
  | 6 => .reveal
  | 7 => .contains
  | 9 => .retired
  | 10 => .binding
  | _ => .unknown

/-- Finish decoding a claim header after reading the variant byte(s):
checks `format == 4`, reads `validator : u8`, and rejects `.unknown`/`.retired`. -/
def finishClaimHeader (kind : ClaimKind) (s : ByteList) : ClaimHeader :=
  match s with
  | .cons fmt (.cons val rest) =>
    match Nat.beq fmt 4 with
    | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
    | true =>
      match kind with
      | .unknown | .retired => { ok := false, kind := kind, validator := val, rest := rest }
      | _ => { ok := true, kind := kind, validator := val, rest := rest }
  | _ => { ok := false, kind := .unknown, validator := 0, rest := .nil }

/-- Decode the header of an `IxVM` Claim (`TagN(4)` with `flag = 14`, single-byte
variant `hi32 = 0 ∧ lo32 < 256`, `format = 4`, `validator : u8`). Matches
`IxVM/IxVM/Source/KernelClaim.lean:1873-1887` byte-for-byte without pulling in
wide 64-bit TagN decoders or typeclass dictionaries. -/
def parseClaimHeader (bs : ByteList) : ClaimHeader :=
  match bs with
  | .cons b rest0 =>
    match Nat.beq b 227 with
    | true => finishClaimHeader .eval rest0
    | false =>
      match Nat.beq b 228 with
      | true => finishClaimHeader .check rest0
      | false =>
        match Nat.beq b 229 with
        | true => finishClaimHeader .checkEnv rest0
        | false =>
          match Nat.beq b 230 with
          | true => finishClaimHeader .reveal rest0
          | false =>
            match Nat.beq b 231 with
            | true => finishClaimHeader .contains rest0
            | false =>
              match Nat.beq b 232 with
              | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
              | true =>
                match rest0 with
                | .cons lo rest1 =>
                  match Nat.beq lo 1 with
                  | true => finishClaimHeader .retired rest1
                  | false =>
                    match Nat.beq lo 2 with
                    | true => finishClaimHeader .binding rest1
                    | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
                | .nil => { ok := false, kind := .unknown, validator := 0, rest := .nil }
  | .nil => { ok := false, kind := .unknown, validator := 0, rest := .nil }

/-- Monomorphic parse result for an optional 32-byte address (`0` = none, `1 || addr32` = some). -/
structure ParseOptAddr where
  ok : Bool
  hasAddr : Bool
  addrBytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse an optional 32-byte address (`KernelClaim.lean:951-961`). -/
def parseOptAddr (s : ByteList) : ParseOptAddr :=
  match s with
  | .nil => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }
  | .cons tag rest =>
    match Nat.beq tag 0 with
    | true => { ok := true, hasAddr := false, addrBytes := .nil, rest := rest }
    | false =>
      match Nat.beq tag 1 with
      | false => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }
      | true =>
        let pA := parseAddrBytes rest
        match pA.ok with
        | true => { ok := true, hasAddr := true, addrBytes := pA.addrBytes, rest := pA.rest }
        | false => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }

/-! ## Section 5: Circuit Intrinsic Boundaries (Wired Post-Hoc in `Schedule.lean`)

These 6 functions match the exact C5 `@[circuit_intrinsic "..."]` signatures
lowered by `IxCCAiur` into `IxVMIO::*` (checked host hint streams on channels
`0, 1, 2, 3, 4, 6, 7`) and `Blake3::*` (certified by `IxCCAiur.Blake3Spec`).
Each Lean body is kept minimal, pure, first-order, and uses every parameter so
relevance analysis preserves the full signature while avoiding ANF bloat; pure
Lean `#guard` tests parameterize witness I/O and BLAKE3 separately. -/

/-- `@[circuit_intrinsic "ixvm.io.read_claim"]`: query `ixvm.io.claim([d0..d7])`
and stream byte-checked claim bytes from channel `0`. -/
def ioReadClaim (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  .cons (Nat.add d0 (Nat.add d1 (Nat.add d2 (Nat.add d3 (Nat.add d4 (Nat.add d5 (Nat.add d6 d7))))))) .nil

/-- `@[circuit_intrinsic "ixvm.io.read_channel"]`: query `ixvm.io.info(channel, key32)`
and stream byte-checked bytes from `channel` (`1`=trees, `2`=constants, `4`=blobs,
`6`=role tables, `7`=eval assumptions). -/
def ioReadChannel (channel : Nat) (key : ByteList) : ByteList :=
  .cons channel key

/-- `@[circuit_intrinsic "ixvm.io.read_tag"]`: query `ixvm.io.tag(channel, key32)`
and range-check the returned reducibility-hint field `< 2^56`. -/
def ioReadTag (channel : Nat) (key : ByteList) : Nat :=
  match key with
  | .nil => channel
  | .cons b _ => Nat.add channel b

/-- `@[circuit_intrinsic "ixvm.io.read_stream"]`: stream `len` byte-checked bytes
starting at `(channel, idx)` via `ixvm.io.read`. -/
def ioReadStream (channel idx len : Nat) : ByteList :=
  .cons (Nat.add channel (Nat.add idx len)) .nil

/-- `@[circuit_intrinsic "blake3.hash"]`: compute the 32-byte BLAKE3 digest of `bs`. -/
def blake3Hash (bs : ByteList) : ByteList :=
  bs

/-- `@[circuit_intrinsic "blake3.hash_words"]`: compute the 8 little-endian 32-bit
BLAKE3 digest words of `bs`. -/
def blake3HashWords (bs : ByteList) : DigestWords :=
  match bs with
  | .nil => { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  | .cons b _ => { w0 := b, w1 := b, w2 := b, w3 := b, w4 := b, w5 := b, w6 := b, w7 := b }

/-! ## Section 6: Pure `#guard` Unit Tests -/

#guard byteListLen (byteListOfWords 1 2 3 4 5 6 7 8) == 32
#guard packDigestBytes? (byteListOfWords 0x04030201 0x08070605 3 4 5 6 7 8) ==
  some { w0 := 0x04030201, w1 := 0x08070605, w2 := 3, w3 := 4, w4 := 5, w5 := 6, w6 := 7, w7 := 8 }
#guard (addressOfWords 1 0 0 0 0 0 0 0).hash.size == 32
#guard (parseTagN4 (byteListOfNatList [0xE4])).flag == 14
#guard (parseTagN4 (byteListOfNatList [0xE4])).lo32 == 4
#guard (parseTagN4 (byteListOfNatList [0xE8, 0x02])).flag == 14
#guard (parseTagN4 (byteListOfNatList [0xE8, 0x02])).lo32 == 10
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).ok == true
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).kind == .check
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).validator == 3
-- Variant 10 (Binding): TagN4 flag=14, val=10 = 8 + 0*256 + 2 -> [0xE8, 0x02]
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).ok == true
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).kind == .binding
-- Variant 9 (retired resource-v1): TagN4 flag=14, val=9 = 8 + 0*256 + 1 -> [0xE8, 0x01] -> rejected!
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).ok == false
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).kind == .retired

end IxCCAiur.IxVM.Wire

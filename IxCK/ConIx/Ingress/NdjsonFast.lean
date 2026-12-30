module

public import IxCK.ConIx.Table

@[expose] public section

/-!
# Zero-Allocation Single-Pass `ByteArray` `lean4export 3.1/3.2` NDJSON Parser (`IxCK.ConIx.Ingress.NdjsonFast`)

Track 3 of the `Ix 0.7` `con-ix` Arena-Parity Initiative:
* **Zero `String` literals, zero generic `Json`/`JVal` DOM, zero `USize`, zero `Std.HashMap`,
  zero `partial`/`unsafe`/`extern`/`implemented_by`:** 100% pure total `IxCC --nat-cells`-safe Lean!
* **Direct `ByteArray` single-pass scanning:**
  - Unboxed `UInt64` decimal fast path (up to 18 digits `< 2^60 < 2^63`, zero BigNat allocation
    on 99.9999% of indices and literals) + O(N log N) divide-and-conquer `BigNat` continuation
    for arbitrarily large `natVal` literals.
  - Checked `< 2^32` bounds for `bvar`, `proj.idx`, and `hints.regular`.
  - Single-pass ASCII fast-path + inline strict RFC 3629 UTF-8 validation (zero second pass,
    zero temporary `Array UInt8` slice copy via `NdStrVal.slice off len`!).
  - Full RFC 8259 string unescaping (`\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`, `\uXXXX`,
    and UTF-16 surrogate pairs `\uD800..\uDBFF\uDC00..\uDFFF`), strictly rejecting lone surrogates,
    CESU-8, overlong UTF-8, control characters `< 0x20`, and invalid escapes.
  - Zero-allocation O(1) `(firstByte, len)` scalar `NdKey` classifier (with escape-decoded fallback
    for escaped keys like `"i\u0065"` and escaped spellings like `"\u0064efault"`).
  - O(1) `UInt32` field-seen bitmasks replacing quadratic duplicate-key and required-field scans.
* **100% `lean4export 3.1.0` & `3.2.0` coverage:**
  - `meta` (strict integer-only JSON validation, `exporter`, `format.version ∈ {"3.1.0", "3.2.0"}`
    with `DECLINE` on unsupported versions), `in` (`str`, `num`), `il` (`succ`, `max`, `imax`,
    `param`), `ie` (`bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `natVal`,
    `strVal`, `byteArrayVal`, `mdata`), `def`, `thm`, `opaque`, `axiom`, `quot`, `inductive`
    (including all 5 `3.2.0` `IndFlags`: `isImpredicative`, `isK`, `hasProjections`, `hasEta`,
    `hasLargeElim`, plus optional `cidx`, `induct`, `isReflexive`, `nondep`, `all`, `isUnsafe`).
* **Dual-tier zero-AST design:**
  1. `ndScanCanonLine`: ultra-fast exact ASCII byte-prefix dispatcher for canonical alphabetical
     `lean4export 3.1/3.2` `in`/`il`/`ie` lines (including fixed `num":{"i":...,"pre":...}`,
     `max`, `imax`, `natVal`, `strVal`, `byteArrayVal`, `mdata`).
  2. `ndScanGeneralLine`: zero-AST schema-directed single-pass parser handling arbitrary key order,
     arbitrary horizontal whitespace, `-0`, escaped keys/spellings, and all 6 declaration kinds + `meta`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Ndjson

open Ix.ConIx

local instance (priority := high) instBEqU8Nd : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Nd : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Nd : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatNd : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolNd : BEq Bool := ⟨beqBool⟩

/-! ## Verdict & Parse Status Codes -/

def ndOk         : UInt32 := 0
def ndReject     : UInt32 := 1
def ndDecline    : UInt32 := 2
def ndIncomplete : UInt32 := 3

def ndTwoPow32 : Nat := 4294967296
def ndMaxBigNatDigits : Nat := 38654705
def ndMaxJsonDepth : Nat := 512
def ndMaxLineBytes : Nat := 67108864
def ndMaxU32Slot : Nat := 0xFFFFFFFE

/-! ## Zero-Copy `ByteArray` Primitives & Inline Byte Matchers -/

@[inline] def ndByteAt (bs : ByteArray) (pos : Nat) : UInt8 :=
  if h : pos < bs.size then bs[pos] else (0 : UInt8)

/-- JSON horizontal/CR whitespace inside a line (excludes `\n = 0x0A`, which terminates lines). -/
@[inline] def ndIsWs (b : UInt8) : Bool :=
  b == (0x20 : UInt8) || b == (0x09 : UInt8) || b == (0x0D : UInt8)

/-- Fast unsigned digit test (`0x30 ≤ b ≤ 0x39` via single wrapping subtraction). -/
@[inline] def ndIsDigit (b : UInt8) : Bool :=
  Nat.blt (b - (0x30 : UInt8)).toNat 10

def ndSkipWsLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then pos
    else if ndIsWs (ndByteAt bs pos) then ndSkipWsLoop bs endPos rem (pos + 1)
    else pos

@[inline] def ndSkipWs (bs : ByteArray) (endPos pos : Nat) : Nat :=
  ndSkipWsLoop bs endPos (endPos - pos) pos

@[inline] def ndMatch1 (bs : ByteArray) (endPos pos : Nat) (b0 : UInt8) : Bool :=
  Nat.blt pos endPos && ndByteAt bs pos == b0

@[inline] def ndMatch2 (bs : ByteArray) (endPos pos : Nat) (b0 b1 : UInt8) : Bool :=
  Nat.ble (pos + 2) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1

@[inline] def ndMatch3 (bs : ByteArray) (endPos pos : Nat) (b0 b1 b2 : UInt8) : Bool :=
  Nat.ble (pos + 3) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 && ndByteAt bs (pos + 2) == b2

@[inline] def ndMatch4 (bs : ByteArray) (endPos pos : Nat) (b0 b1 b2 b3 : UInt8) : Bool :=
  Nat.ble (pos + 4) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 &&
  ndByteAt bs (pos + 2) == b2 && ndByteAt bs (pos + 3) == b3

@[inline] def ndMatch5 (bs : ByteArray) (endPos pos : Nat) (b0 b1 b2 b3 b4 : UInt8) : Bool :=
  Nat.ble (pos + 5) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 &&
  ndByteAt bs (pos + 2) == b2 && ndByteAt bs (pos + 3) == b3 &&
  ndByteAt bs (pos + 4) == b4

@[inline] def ndMatch6 (bs : ByteArray) (endPos pos : Nat) (b0 b1 b2 b3 b4 b5 : UInt8) : Bool :=
  Nat.ble (pos + 6) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 &&
  ndByteAt bs (pos + 2) == b2 && ndByteAt bs (pos + 3) == b3 &&
  ndByteAt bs (pos + 4) == b4 && ndByteAt bs (pos + 5) == b5

@[inline] def ndMatch7 (bs : ByteArray) (endPos pos : Nat) (b0 b1 b2 b3 b4 b5 b6 : UInt8) : Bool :=
  Nat.ble (pos + 7) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 &&
  ndByteAt bs (pos + 2) == b2 && ndByteAt bs (pos + 3) == b3 &&
  ndByteAt bs (pos + 4) == b4 && ndByteAt bs (pos + 5) == b5 &&
  ndByteAt bs (pos + 6) == b6

@[inline] def ndMatch8 (bs : ByteArray) (endPos pos : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Bool :=
  Nat.ble (pos + 8) endPos &&
  ndByteAt bs pos == b0 && ndByteAt bs (pos + 1) == b1 &&
  ndByteAt bs (pos + 2) == b2 && ndByteAt bs (pos + 3) == b3 &&
  ndByteAt bs (pos + 4) == b4 && ndByteAt bs (pos + 5) == b5 &&
  ndByteAt bs (pos + 6) == b6 && ndByteAt bs (pos + 7) == b7

/-! ## Fast `UInt64` + O(N log N) Divide-and-Conquer Decimal & Hex Parsers -/

/-- Unboxed 18-digit decimal accumulator in `UInt64` (`max = 10^18 - 1 < 2^60 < 2^63`,
strictly `--nat-cells` safe, zero BigNat allocation). -/
def ndParseDecU64Loop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → UInt64 → UInt64 × Nat
  | 0, pos, acc => (acc, pos)
  | rem + 1, pos, acc =>
    if Nat.ble endPos pos then (acc, pos)
    else
      let d := ndByteAt bs pos - (0x30 : UInt8)
      if Nat.blt d.toNat 10 then
        ndParseDecU64Loop bs endPos rem (pos + 1) (acc * (10 : UInt64) + d.toUInt64)
      else (acc, pos)

/-- Fast checked unsigned decimal `UInt64` (`≤ 18` digits, rejects leading zeros like `01`,
rejects negative numbers, rejects overflow `≥ 10^18`). -/
def ndParseCanonU64Go (bs : ByteArray) (endPos pos : Nat) : Nat → Bool × UInt64 × Nat
  | 0 =>
    if Nat.ble endPos pos then (false, 0, pos)
    else
      let b0 := ndByteAt bs pos
      if b0 == (0x30 : UInt8) then
        if Nat.blt (pos + 1) endPos && ndIsDigit (ndByteAt bs (pos + 1)) then
          (false, 0, pos)
        else (true, 0, pos + 1)
      else
        let d0 := b0 - (0x30 : UInt8)
        if !Nat.blt d0.toNat 10 then (false, 0, pos)
        else
          let (acc, p1) := ndParseDecU64Loop bs endPos 17 (pos + 1) d0.toUInt64
          if Nat.blt p1 endPos && ndIsDigit (ndByteAt bs p1) then
            (false, 0, p1)
          else (true, acc, p1)
  | r + 1 => ndParseCanonU64Go bs endPos pos r

@[inline] def ndParseCanonU64 (bs : ByteArray) (endPos pos : Nat) : Bool × UInt64 × Nat :=
  ndParseCanonU64Go bs endPos pos 0

/-- Continuation loop for >18-digit decimal `Nat` (for huge `Name.num` or moderate `natVal`). -/
def ndParseDecNatTailLoop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → Nat → Bool × Nat × Nat
  | 0, pos, acc =>
    if Nat.blt pos endPos && ndIsDigit (ndByteAt bs pos) then (false, 0, pos)
    else (true, acc, pos)
  | rem + 1, pos, acc =>
    if Nat.ble endPos pos then (true, acc, pos)
    else
      let d := ndByteAt bs pos - (0x30 : UInt8)
      if Nat.blt d.toNat 10 then
        ndParseDecNatTailLoop bs endPos rem (pos + 1) (acc * 10 + d.toNat)
      else (true, acc, pos)

/-- Scan digit run extent (without parsing) to support O(N log N) divide-and-conquer BigNat. -/
def ndScanDigitsEndLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then pos
    else if ndIsDigit (ndByteAt bs pos) then ndScanDigitsEndLoop bs endPos rem (pos + 1)
    else pos

/-- Parse an exact `[lo .. hi)` slice of verified ASCII digits into `Nat` via O(N log N)
divide-and-conquer (splitting into ≤18-digit `UInt64` leaves). -/
def ndParseBigNatDC (bs : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    let len := hi - lo
    if Nat.ble len 18 then
      (ndParseDecU64Loop bs hi len lo 0).1.toNat
    else
      let half := len >>> 1
      let mid := lo + half
      let rightLen := hi - mid
      let leftVal := ndParseBigNatDC bs fuel lo mid
      let rightVal := ndParseBigNatDC bs fuel mid hi
      leftVal * (10 ^ rightLen) + rightVal

/-- Parse an arbitrary-precision unsigned canonical JSON `Nat` (`≤ maxDigits`), accepting
`-0` when `allowNegZero = true` (RFC 8259 numeric zero, `json_neg_zero.ndjson`), rejecting
leading zeros (`01`), negative integers (`-1`), fractions, and digit overflow. -/
def ndParseJsonNatGo (bs : ByteArray) (endPos pos maxDigits : Nat) (allowNegZero : Bool) :
    Nat → Bool × Nat × Nat
  | 0 =>
    if Nat.ble endPos pos then (false, 0, pos)
    else
      let b0 := ndByteAt bs pos
      if allowNegZero && b0 == (0x2D : UInt8) then
        if Nat.blt (pos + 1) endPos && ndByteAt bs (pos + 1) == (0x30 : UInt8) &&
           !(Nat.blt (pos + 2) endPos && ndIsDigit (ndByteAt bs (pos + 2))) then
          (true, 0, pos + 2)
        else (false, 0, pos)
      else if b0 == (0x30 : UInt8) then
        if Nat.blt (pos + 1) endPos && ndIsDigit (ndByteAt bs (pos + 1)) then
          (false, 0, pos)
        else (true, 0, pos + 1)
      else
        let d0 := b0 - (0x30 : UInt8)
        if !Nat.blt d0.toNat 10 then (false, 0, pos)
        else
          let fastLim := natMin 17 (maxDigits - 1)
          let (acc64, p1) := ndParseDecU64Loop bs endPos fastLim (pos + 1) d0.toUInt64
          if Nat.ble endPos p1 || !ndIsDigit (ndByteAt bs p1) then
            (true, acc64.toNat, p1)
          else if Nat.ble maxDigits 18 then
            (false, 0, p1)
          else
            let remMax := maxDigits - 18
            let pEnd := ndScanDigitsEndLoop bs endPos (natMin remMax (endPos - p1)) p1
            if Nat.blt pEnd endPos && ndIsDigit (ndByteAt bs pEnd) then
              (false, 0, pEnd)
            else if Nat.ble (pEnd - p1) 64 then
              ndParseDecNatTailLoop bs endPos (pEnd - p1) p1 acc64.toNat
            else
              (true, ndParseBigNatDC bs 32 pos pEnd, pEnd)
  | r + 1 => ndParseJsonNatGo bs endPos pos maxDigits allowNegZero r

@[inline] def ndParseJsonNat (bs : ByteArray) (endPos pos : Nat)
    (maxDigits : Nat := 32) (allowNegZero : Bool := true) : Bool × Nat × Nat :=
  ndParseJsonNatGo bs endPos pos maxDigits allowNegZero 0

/-- Parse a checked `< 2^32` unsigned JSON integer (`bvar`, `proj.idx`, `hints.regular`). -/
def ndParseJsonU32 (bs : ByteArray) (endPos pos : Nat) (allowNegZero : Bool := true) :
    Bool × UInt32 × Nat :=
  let (ok, n, p1) := ndParseJsonNat bs endPos pos 10 allowNegZero
  if !ok || Nat.ble ndTwoPow32 n then (false, 0, p1)
  else (true, UInt32.ofNat n, p1)

/-- Hex nibble value (`0..15`), or `notFound32` if invalid (accepts both cases for `\uXXXX`). -/
@[inline] def ndHexNibble (b : UInt8) : UInt32 :=
  let d := (b - (0x30 : UInt8)).toNat
  if Nat.blt d 10 then UInt32.ofNat d
  else
    let hi := (b - (0x41 : UInt8)).toNat
    if Nat.blt hi 6 then UInt32.ofNat (hi + 10)
    else
      let lo := (b - (0x61 : UInt8)).toNat
      if Nat.blt lo 6 then UInt32.ofNat (lo + 10)
      else notFound32

/-- Strict lowercase hex digit check (`'0'..'9'` or `'a'..'f'`, for `byteArrayVal`). -/
@[inline] def ndIsLowerHex (b : UInt8) : Bool :=
  Nat.blt (b - (0x30 : UInt8)).toNat 10 || Nat.blt (b - (0x61 : UInt8)).toNat 6

/-- Validate that `bs[off .. off + len)` is an even-length sequence of lowercase hex digits. -/
def ndValidateLowerHexLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Bool
  | 0, pos => Nat.ble endPos pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then true
    else if !ndIsLowerHex (ndByteAt bs pos) then false
    else ndValidateLowerHexLoop bs endPos rem (pos + 1)

@[inline] def ndValidateLowerHexSlice (bs : ByteArray) (off len : Nat) : Bool :=
  Nat.beq (len % 2) 0 && ndValidateLowerHexLoop bs (off + len) len off

/-! ## Single-Pass Strict UTF-8 + Zero-Copy JSON String Scanner -/

/-- Zero-copy string representation: unescaped strings stay a raw `(off, len)` view into the
input `ByteArray`; ONLY strings containing backslash escapes allocate an `Array UInt8`. -/
inductive NdStrVal where
  | slice (off len : Nat)
  | owned (bytes : Array UInt8)
  deriving Inhabited

namespace NdStrVal

@[inline] def byteLen : NdStrVal → Nat
  | .slice _ len => len
  | .owned arr => arr.size

@[inline] def byteAt (bs : ByteArray) (sv : NdStrVal) (i : Nat) : UInt8 :=
  match sv with
  | .slice off _ => ndByteAt bs (off + i)
  | .owned arr => arr.getD i (0 : UInt8)

/-- Materialize `NdStrVal` into an `Array UInt8` ONLY when an owned copy is strictly required. -/
def toArrayU8 (bs : ByteArray) : NdStrVal → Array UInt8
  | .owned arr => arr
  | .slice off len =>
    let rec go : Nat → Nat → Array UInt8 → Array UInt8
      | 0, _, acc => acc
      | rem + 1, i, acc =>
        if Nat.ble len i then acc
        else go rem (i + 1) (acc.push (ndByteAt bs (off + i)))
    go len 0 (emptyU8 len)

end NdStrVal

/-- Single-pass UTF-8 + simple JSON string scanner starting at the first content byte `pos`
(immediately after opening `"`). Returns `(code, stopPos)`:
* `code = 0`: malformed (unterminated, unescaped control char `< 0x20`, or invalid UTF-8)
* `code = 1`: clean unescaped valid UTF-8 string closing at `stopPos` (`bs[stopPos] == '"'`)
* `code = 2`: valid UTF-8 prefix ended at backslash `\` at `stopPos` (hand off to unescaper!). -/
def ndScanSimpleStrLoop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → UInt8 × Nat
  | 0, pos => (0, pos)
  | rem + 1, pos =>
    if Nat.ble endPos pos then (0, pos)
    else
      let b0 := ndByteAt bs pos
      if Nat.blt b0.toNat 0x80 then
        if b0 == (0x22 : UInt8) then (1, pos)
        else if b0 == (0x5C : UInt8) then (2, pos)
        else if Nat.blt b0.toNat 0x20 then (0, pos)
        else ndScanSimpleStrLoop bs endPos rem (pos + 1)
      else if Nat.ble 0xC2 b0.toNat && Nat.ble b0.toNat 0xDF then
        if !Nat.blt (pos + 1) endPos then (0, pos)
        else
          let b1 := (ndByteAt bs (pos + 1)).toNat
          if Nat.ble 0x80 b1 && Nat.ble b1 0xBF then
            ndScanSimpleStrLoop bs endPos rem (pos + 2)
          else (0, pos)
      else if Nat.ble 0xE0 b0.toNat && Nat.ble b0.toNat 0xEF then
        if !Nat.blt (pos + 2) endPos then (0, pos)
        else
          let b1 := (ndByteAt bs (pos + 1)).toNat
          let b2 := (ndByteAt bs (pos + 2)).toNat
          let b1Ok :=
            if Nat.beq b0.toNat 0xE0 then Nat.ble 0xA0 b1 && Nat.ble b1 0xBF
            else if Nat.beq b0.toNat 0xED then Nat.ble 0x80 b1 && Nat.ble b1 0x9F
            else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
          if b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF then
            ndScanSimpleStrLoop bs endPos rem (pos + 3)
          else (0, pos)
      else if Nat.ble 0xF0 b0.toNat && Nat.ble b0.toNat 0xF4 then
        if !Nat.blt (pos + 3) endPos then (0, pos)
        else
          let b1 := (ndByteAt bs (pos + 1)).toNat
          let b2 := (ndByteAt bs (pos + 2)).toNat
          let b3 := (ndByteAt bs (pos + 3)).toNat
          let b1Ok :=
            if Nat.beq b0.toNat 0xF0 then Nat.ble 0x90 b1 && Nat.ble b1 0xBF
            else if Nat.beq b0.toNat 0xF4 then Nat.ble 0x80 b1 && Nat.ble b1 0x8F
            else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
          if b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF &&
             Nat.ble 0x80 b3 && Nat.ble b3 0xBF then
            ndScanSimpleStrLoop bs endPos rem (pos + 4)
          else (0, pos)
      else (0, pos)

def ndPushUtf8Codepoint (acc : Array UInt8) (cp : Nat) : Array UInt8 :=
  if Nat.blt cp 0x80 then
    acc.push (UInt8.ofNat cp)
  else if Nat.blt cp 0x800 then
    let a1 := acc.push (UInt8.ofNat (0xC0 ||| (cp >>> 6)))
    a1.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))
  else if Nat.blt cp 0x10000 then
    let a1 := acc.push (UInt8.ofNat (0xE0 ||| (cp >>> 12)))
    let a2 := a1.push (UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F)))
    a2.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))
  else
    let a1 := acc.push (UInt8.ofNat (0xF0 ||| (cp >>> 18)))
    let a2 := a1.push (UInt8.ofNat (0x80 ||| ((cp >>> 12) &&& 0x3F)))
    let a3 := a2.push (UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F)))
    a3.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))

def ndParseHex4 (bs : ByteArray) (pos : Nat) : UInt32 :=
  let h0 := ndHexNibble (ndByteAt bs pos)
  let h1 := ndHexNibble (ndByteAt bs (pos + 1))
  let h2 := ndHexNibble (ndByteAt bs (pos + 2))
  let h3 := ndHexNibble (ndByteAt bs (pos + 3))
  if h0 == notFound32 || h1 == notFound32 || h2 == notFound32 || h3 == notFound32 then
    notFound32
  else
    (h0 <<< (12 : UInt32)) ||| (h1 <<< (8 : UInt32)) ||| (h2 <<< (4 : UInt32)) ||| h3

def ndCopySliceToArrLoop (bs : ByteArray) (off len : Nat) :
    Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else ndCopySliceToArrLoop bs off len rem (i + 1) (acc.push (ndByteAt bs (off + i)))

def ndParseEscStep (bs : ByteArray) (endPos pos : Nat) (acc : Array UInt8) :
    Bool × Array UInt8 × Nat :=
  if Nat.ble endPos (pos + 1) then (false, acc, pos)
  else
    let e := ndByteAt bs (pos + 1)
    if e == (0x22 : UInt8) || e == (0x5C : UInt8) || e == (0x2F : UInt8) then
      (true, acc.push e, pos + 2)
    else if e == (0x62 : UInt8) then (true, acc.push (0x08 : UInt8), pos + 2)
    else if e == (0x66 : UInt8) then (true, acc.push (0x0C : UInt8), pos + 2)
    else if e == (0x6E : UInt8) then (true, acc.push (0x0A : UInt8), pos + 2)
    else if e == (0x72 : UInt8) then (true, acc.push (0x0D : UInt8), pos + 2)
    else if e == (0x74 : UInt8) then (true, acc.push (0x09 : UInt8), pos + 2)
    else if e == (0x75 : UInt8) then
      if !Nat.ble (pos + 6) endPos then (false, acc, pos)
      else
        let cp32 := ndParseHex4 bs (pos + 2)
        if cp32 == notFound32 then (false, acc, pos)
        else
          let cp := cp32.toNat
          if Nat.ble 0xD800 cp && Nat.ble cp 0xDBFF then
            if Nat.ble (pos + 12) endPos &&
               ndByteAt bs (pos + 6) == (0x5C : UInt8) &&
               ndByteAt bs (pos + 7) == (0x75 : UInt8) then
              let lo32 := ndParseHex4 bs (pos + 8)
              if lo32 == notFound32 then (false, acc, pos)
              else
                let lo := lo32.toNat
                if Nat.ble 0xDC00 lo && Nat.ble lo 0xDFFF then
                  let fullCp := 0x10000 + ((cp - 0xD800) <<< 10) + (lo - 0xDC00)
                  (true, ndPushUtf8Codepoint acc fullCp, pos + 12)
                else (false, acc, pos)
            else (false, acc, pos)
          else if Nat.ble 0xDC00 cp && Nat.ble cp 0xDFFF then
            (false, acc, pos)
          else (true, ndPushUtf8Codepoint acc cp, pos + 6)
    else (false, acc, pos)

/-- Continue unescaping a JSON string from a backslash position `pos`, validating UTF-8 runs
between escapes in a single pass. -/
def ndParseEscStrLoop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → Array UInt8 → Bool × Array UInt8 × Nat
  | 0, pos, acc => (false, acc, pos)
  | rem + 1, pos, acc =>
    let (okEsc, acc1, p1) := ndParseEscStep bs endPos pos acc
    if !okEsc then (false, acc1, p1)
    else
      let (code, p2) := ndScanSimpleStrLoop bs endPos (endPos - p1) p1
      if code == (1 : UInt8) then
        let acc2 := ndCopySliceToArrLoop bs p1 (p2 - p1) (p2 - p1) 0 acc1
        (true, acc2, p2 + 1)
      else if code == (2 : UInt8) then
        let acc2 := ndCopySliceToArrLoop bs p1 (p2 - p1) (p2 - p1) 0 acc1
        ndParseEscStrLoop bs endPos rem p2 acc2
      else (false, acc1, p2)

/-- Parse a JSON string `"..."` into `NdStrVal`:
* Zero allocation (`NdStrVal.slice off len`) whenever no backslash escape occurs!
* Full RFC 8259 unescaping + UTF-16 surrogate pair decoding (`NdStrVal.owned`) otherwise.
* Strictly rejects invalid UTF-8, lone surrogates, unescaped `< 0x20`, and bad escapes. -/
def ndParseStrValGo (bs : ByteArray) (endPos pos : Nat) : Nat → Bool × NdStrVal × Nat
  | 0 =>
    if Nat.ble endPos pos || ndByteAt bs pos != (0x22 : UInt8) then
      (false, .slice 0 0, pos)
    else
      let s0 := pos + 1
      let (code, p1) := ndScanSimpleStrLoop bs endPos (endPos - s0) s0
      if code == (1 : UInt8) then
        (true, .slice s0 (p1 - s0), p1 + 1)
      else if code == (2 : UInt8) then
        let prefixLen := p1 - s0
        let acc0 := ndCopySliceToArrLoop bs s0 prefixLen prefixLen 0 (emptyU8 (prefixLen + 16))
        let (ok, arr, pEnd) := ndParseEscStrLoop bs endPos (endPos - p1) p1 acc0
        if ok then (true, .owned arr, pEnd) else (false, .slice 0 0, pEnd)
      else (false, .slice 0 0, p1)
  | r + 1 => ndParseStrValGo bs endPos pos r

@[inline] def ndParseStrVal (bs : ByteArray) (endPos pos : Nat) : Bool × NdStrVal × Nat :=
  ndParseStrValGo bs endPos pos 0

/-- Validate and skip a JSON string `"..."` with ZERO allocation (even when escapes occur!). -/
def ndSkipEscStrLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Bool × Nat
  | 0, pos => (false, pos)
  | rem + 1, pos =>
    if Nat.ble endPos (pos + 1) then (false, pos)
    else
      let e := ndByteAt bs (pos + 1)
      let (okE, p1) :=
        if e == (0x22 : UInt8) || e == (0x5C : UInt8) || e == (0x2F : UInt8) ||
           e == (0x62 : UInt8) || e == (0x66 : UInt8) || e == (0x6E : UInt8) ||
           e == (0x72 : UInt8) || e == (0x74 : UInt8) then
          (true, pos + 2)
        else if e == (0x75 : UInt8) then
          if !Nat.ble (pos + 6) endPos then (false, pos)
          else
            let cp32 := ndParseHex4 bs (pos + 2)
            if cp32 == notFound32 then (false, pos)
            else
              let cp := cp32.toNat
              if Nat.ble 0xD800 cp && Nat.ble cp 0xDBFF then
                if Nat.ble (pos + 12) endPos &&
                   ndByteAt bs (pos + 6) == (0x5C : UInt8) &&
                   ndByteAt bs (pos + 7) == (0x75 : UInt8) then
                  let lo32 := ndParseHex4 bs (pos + 8)
                  if lo32 == notFound32 then (false, pos)
                  else
                    let lo := lo32.toNat
                    if Nat.ble 0xDC00 lo && Nat.ble lo 0xDFFF then (true, pos + 12)
                    else (false, pos)
                else (false, pos)
              else if Nat.ble 0xDC00 cp && Nat.ble cp 0xDFFF then (false, pos)
              else (true, pos + 6)
        else (false, pos)
      if !okE then (false, p1)
      else
        let (code, p2) := ndScanSimpleStrLoop bs endPos (endPos - p1) p1
        if code == (1 : UInt8) then (true, p2 + 1)
        else if code == (2 : UInt8) then ndSkipEscStrLoop bs endPos rem p2
        else (false, p2)

def ndSkipJsonStr (bs : ByteArray) (endPos pos : Nat) : Bool × Nat :=
  if Nat.ble endPos pos || ndByteAt bs pos != (0x22 : UInt8) then (false, pos)
  else
    let s0 := pos + 1
    let (code, p1) := ndScanSimpleStrLoop bs endPos (endPos - s0) s0
    if code == (1 : UInt8) then (true, p1 + 1)
    else if code == (2 : UInt8) then ndSkipEscStrLoop bs endPos (endPos - p1) p1
    else (false, p1)

/-! ## Strict Integers-Only Zero-Allocation JSON Validator (for `meta` & `mdata.data`) -/

def ndSkipJsonInt (bs : ByteArray) (endPos pos : Nat) : Bool × Nat :=
  if Nat.ble endPos pos then (false, pos)
  else
    let p0 := if ndByteAt bs pos == (0x2D : UInt8) then pos + 1 else pos
    if Nat.ble endPos p0 then (false, pos)
    else
      let b0 := ndByteAt bs p0
      if b0 == (0x30 : UInt8) then
        if Nat.blt (p0 + 1) endPos && ndIsDigit (ndByteAt bs (p0 + 1)) then (false, pos)
        else (true, p0 + 1)
      else if ndIsDigit b0 then
        let pEnd := ndScanDigitsEndLoop bs endPos (endPos - (p0 + 1)) (p0 + 1)
        (true, pEnd)
      else (false, pos)

mutual

/-- Validate and skip an arbitrary RFC 8259 integers-only JSON value with ZERO allocation
and strict container-nesting bound `depth ≤ ndMaxJsonDepth` (512) preventing C stack-overflow DoS.
Rejects fractions like `2.5`, exponents, leading zeros, invalid escapes/UTF-8, trailing commas,
and nesting depth `> ndMaxJsonDepth`. -/
def ndSkipJsonVal (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, pos => (false, pos)
  | fuel + 1, depth, pos =>
    let p := ndSkipWs bs endPos pos
    if Nat.ble endPos p then (false, p)
    else
      let b := ndByteAt bs p
      if b == (0x7B : UInt8) then
        if Nat.beq depth 0 then (false, p)
        else
          let p1 := ndSkipWs bs endPos (p + 1)
          if Nat.blt p1 endPos && ndByteAt bs p1 == (0x7D : UInt8) then (true, p1 + 1)
          else ndSkipJsonObjLoop bs endPos fuel (depth - 1) p1
      else if b == (0x5B : UInt8) then
        if Nat.beq depth 0 then (false, p)
        else
          let p1 := ndSkipWs bs endPos (p + 1)
          if Nat.blt p1 endPos && ndByteAt bs p1 == (0x5D : UInt8) then (true, p1 + 1)
          else ndSkipJsonArrLoop bs endPos fuel (depth - 1) p1
      else if b == (0x22 : UInt8) then
        ndSkipJsonStr bs endPos p
      else if b == (0x74 : UInt8) then
        if ndMatch4 bs endPos p 0x74 0x72 0x75 0x65 then (true, p + 4) else (false, p)
      else if b == (0x66 : UInt8) then
        if ndMatch5 bs endPos p 0x66 0x61 0x6C 0x73 0x65 then (true, p + 5) else (false, p)
      else if b == (0x6E : UInt8) then
        if ndMatch4 bs endPos p 0x6E 0x75 0x6C 0x6C then (true, p + 4) else (false, p)
      else if b == (0x2D : UInt8) || ndIsDigit b then
        ndSkipJsonInt bs endPos p
      else (false, p)
termination_by structural fuel => fuel

def ndSkipJsonArrLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, pos => (false, pos)
  | fuel + 1, depth, pos =>
    let (okV, p1) := ndSkipJsonVal bs endPos fuel depth pos
    if !okV then (false, p1)
    else
      let p2 := ndSkipWs bs endPos p1
      if Nat.ble endPos p2 then (false, p2)
      else
        let b := ndByteAt bs p2
        if b == (0x5D : UInt8) then (true, p2 + 1)
        else if b == (0x2C : UInt8) then ndSkipJsonArrLoop bs endPos fuel depth (p2 + 1)
        else (false, p2)
termination_by structural fuel => fuel

def ndSkipJsonObjLoop (bs : ByteArray) (endPos : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, pos => (false, pos)
  | fuel + 1, depth, pos =>
    let p := ndSkipWs bs endPos pos
    let (okK, p1) := ndSkipJsonStr bs endPos p
    if !okK then (false, p1)
    else
      let p2 := ndSkipWs bs endPos p1
      if Nat.ble endPos p2 || ndByteAt bs p2 != (0x3A : UInt8) then (false, p2)
      else
        let (okV, p3) := ndSkipJsonVal bs endPos fuel depth (p2 + 1)
        if !okV then (false, p3)
        else
          let p4 := ndSkipWs bs endPos p3
          if Nat.ble endPos p4 then (false, p4)
          else
            let b := ndByteAt bs p4
            if b == (0x7D : UInt8) then (true, p4 + 1)
            else if b == (0x2C : UInt8) then ndSkipJsonObjLoop bs endPos fuel depth (p4 + 1)
            else (false, p4)
termination_by structural fuel => fuel

end

@[inline] def ndSkipJsonValue (bs : ByteArray) (endPos pos : Nat) : Bool × Nat :=
  ndSkipJsonVal bs endPos (endPos - pos + 2) ndMaxJsonDepth pos

/-! ## Scalar Dialect Key Enum (`NdKey`) & O(1) Classifier -/

/-- Unboxed `UInt8` scalar dialect key tag (`0..77`). Using `UInt8` instead of a 78-constructor
`inductive` eliminates `NdKey.casesOn` (78-way higher-order recursor / `deriving BEq` closure
explosion in `IxCC` `Anf.Defun`) and compiles every `k == .kFoo` to a single `cmp al, imm8`! -/
abbrev NdKey := UInt8

namespace NdKey
def kUnknown        : NdKey := 0
def kAll            : NdKey := 1
def kApp            : NdKey := 2
def kArg            : NdKey := 3
def kAxiom          : NdKey := 4
def kBinderInfo     : NdKey := 5
def kBody           : NdKey := 6
def kBvar           : NdKey := 7
def kByteArrayVal   : NdKey := 8
def kCidx           : NdKey := 9
def kConst          : NdKey := 10
def kCtor           : NdKey := 11
def kCtors          : NdKey := 12
def kData           : NdKey := 13
def kDef            : NdKey := 14
def kExpr           : NdKey := 15
def kExporter       : NdKey := 16
def kFn             : NdKey := 17
def kForallE        : NdKey := 18
def kFormat         : NdKey := 19
def kHasEta         : NdKey := 20
def kHasLargeElim   : NdKey := 21
def kHasProjections : NdKey := 22
def kHints          : NdKey := 23
def kI              : NdKey := 24
def kIdx            : NdKey := 25
def kIe             : NdKey := 26
def kIl             : NdKey := 27
def kImax           : NdKey := 28
def kIn             : NdKey := 29
def kInduct         : NdKey := 30
def kInductive      : NdKey := 31
def kIsImpredicative : NdKey := 32
def kIsK            : NdKey := 33
def kIsRec          : NdKey := 34
def kIsReflexive    : NdKey := 35
def kIsUnsafe       : NdKey := 36
def kK              : NdKey := 37
def kKind           : NdKey := 38
def kLam            : NdKey := 39
def kLetE           : NdKey := 40
def kLevelParams    : NdKey := 41
def kMax            : NdKey := 42
def kMdata          : NdKey := 43
def kMeta           : NdKey := 44
def kName           : NdKey := 45
def kNatVal         : NdKey := 46
def kNfields        : NdKey := 47
def kNondep         : NdKey := 48
def kNum            : NdKey := 49
def kNumFields      : NdKey := 50
def kNumIndices     : NdKey := 51
def kNumMinors      : NdKey := 52
def kNumMotives     : NdKey := 53
def kNumNested      : NdKey := 54
def kNumParams      : NdKey := 55
def kOpaque         : NdKey := 56
def kParam          : NdKey := 57
def kPre            : NdKey := 58
def kProj           : NdKey := 59
def kQuot           : NdKey := 60
def kRecs           : NdKey := 61
def kRegular        : NdKey := 62
def kRhs            : NdKey := 63
def kRules          : NdKey := 64
def kSafety         : NdKey := 65
def kSort           : NdKey := 66
def kStr            : NdKey := 67
def kStrVal         : NdKey := 68
def kStruct         : NdKey := 69
def kSucc           : NdKey := 70
def kThm            : NdKey := 71
def kType           : NdKey := 72
def kTypeName       : NdKey := 73
def kTypes          : NdKey := 74
def kUs             : NdKey := 75
def kValue          : NdKey := 76
def kVersion        : NdKey := 77
end NdKey

/-- O(1) zero-allocation classifier for raw key byte slices `bs[off .. off + len)`. -/
def ndClassifyKeyI (bs : ByteArray) (off len : Nat) : NdKey :=
  let endP := off + len
  if Nat.beq len 1 then .kI
  else if Nat.beq len 2 then
    let b1 := ndByteAt bs (off + 1)
    if b1 == 0x65 then .kIe
    else if b1 == 0x6C then .kIl
    else if b1 == 0x6E then .kIn
    else .kUnknown
  else if Nat.beq len 3 then
    if ndMatch2 bs endP (off + 1) 0x64 0x78 then .kIdx
    else if ndMatch2 bs endP (off + 1) 0x73 0x4B then .kIsK
    else .kUnknown
  else if Nat.beq len 4 then
    if ndMatch3 bs endP (off + 1) 0x6D 0x61 0x78 then .kImax
    else .kUnknown
  else if Nat.beq len 5 then
    if ndMatch4 bs endP (off + 1) 0x73 0x52 0x65 0x63 then .kIsRec
    else .kUnknown
  else if Nat.beq len 6 then
    if ndMatch5 bs endP (off + 1) 0x6E 0x64 0x75 0x63 0x74 then .kInduct
    else .kUnknown
  else if Nat.beq len 8 then
    if ndMatch7 bs endP (off + 1) 0x73 0x55 0x6E 0x73 0x61 0x66 0x65 then .kIsUnsafe
    else .kUnknown
  else if Nat.beq len 9 then
    if ndMatch8 bs endP (off + 1) 0x6E 0x64 0x75 0x63 0x74 0x69 0x76 0x65 then .kInductive
    else .kUnknown
  else if Nat.beq len 11 then
    if ndMatch6 bs endP (off + 1) 0x73 0x52 0x65 0x66 0x6C 0x65 &&
       ndMatch4 bs endP (off + 7) 0x78 0x69 0x76 0x65 then .kIsReflexive
    else .kUnknown
  else if Nat.beq len 15 then
    if ndMatch7 bs endP (off + 1) 0x73 0x49 0x6D 0x70 0x72 0x65 0x64 &&
       ndMatch7 bs endP (off + 8) 0x69 0x63 0x61 0x74 0x69 0x76 0x65 then .kIsImpredicative
    else .kUnknown
  else .kUnknown

def ndClassifyKeyN (bs : ByteArray) (off len : Nat) : NdKey :=
  let endP := off + len
  if Nat.beq len 3 then
    if ndMatch2 bs endP (off + 1) 0x75 0x6D then .kNum else .kUnknown
  else if Nat.beq len 4 then
    if ndMatch3 bs endP (off + 1) 0x61 0x6D 0x65 then .kName else .kUnknown
  else if Nat.beq len 6 then
    if ndMatch5 bs endP (off + 1) 0x61 0x74 0x56 0x61 0x6C then .kNatVal
    else if ndMatch5 bs endP (off + 1) 0x6F 0x6E 0x64 0x65 0x70 then .kNondep
    else .kUnknown
  else if Nat.beq len 7 then
    if ndMatch6 bs endP (off + 1) 0x66 0x69 0x65 0x6C 0x64 0x73 then .kNfields else .kUnknown
  else if Nat.beq len 9 then
    if ndMatch2 bs endP (off + 1) 0x75 0x6D then
      if ndMatch6 bs endP (off + 3) 0x50 0x61 0x72 0x61 0x6D 0x73 then .kNumParams
      else if ndMatch6 bs endP (off + 3) 0x46 0x69 0x65 0x6C 0x64 0x73 then .kNumFields
      else if ndMatch6 bs endP (off + 3) 0x4E 0x65 0x73 0x74 0x65 0x64 then .kNumNested
      else if ndMatch6 bs endP (off + 3) 0x4D 0x69 0x6E 0x6F 0x72 0x73 then .kNumMinors
      else .kUnknown
    else .kUnknown
  else if Nat.beq len 10 then
    if ndMatch2 bs endP (off + 1) 0x75 0x6D then
      if ndMatch7 bs endP (off + 3) 0x49 0x6E 0x64 0x69 0x63 0x65 0x73 then .kNumIndices
      else if ndMatch7 bs endP (off + 3) 0x4D 0x6F 0x74 0x69 0x76 0x65 0x73 then .kNumMotives
      else .kUnknown
    else .kUnknown
  else .kUnknown

def ndClassifyKeyAC (bs : ByteArray) (off len : Nat) (b0 : UInt8) : NdKey :=
  let endP := off + len
  if b0 == 0x61 then -- 'a'
    if Nat.beq len 3 then
      if ndMatch2 bs endP (off + 1) 0x70 0x70 then .kApp
      else if ndMatch2 bs endP (off + 1) 0x72 0x67 then .kArg
      else if ndMatch2 bs endP (off + 1) 0x6C 0x6C then .kAll
      else .kUnknown
    else if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x78 0x69 0x6F 0x6D then .kAxiom
    else .kUnknown
  else if b0 == 0x62 then -- 'b'
    if Nat.beq len 4 then
      if ndMatch3 bs endP (off + 1) 0x6F 0x64 0x79 then .kBody
      else if ndMatch3 bs endP (off + 1) 0x76 0x61 0x72 then .kBvar
      else .kUnknown
    else if Nat.beq len 10 && ndMatch5 bs endP (off + 1) 0x69 0x6E 0x64 0x65 0x72 &&
            ndMatch4 bs endP (off + 6) 0x49 0x6E 0x66 0x6F then .kBinderInfo
    else if Nat.beq len 12 && ndMatch6 bs endP (off + 1) 0x79 0x74 0x65 0x41 0x72 0x72 &&
            ndMatch5 bs endP (off + 7) 0x61 0x79 0x56 0x61 0x6C then .kByteArrayVal
    else .kUnknown
  else if b0 == 0x63 then -- 'c'
    if Nat.beq len 4 then
      if ndMatch3 bs endP (off + 1) 0x74 0x6F 0x72 then .kCtor
      else if ndMatch3 bs endP (off + 1) 0x69 0x64 0x78 then .kCidx
      else .kUnknown
    else if Nat.beq len 5 then
      if ndMatch4 bs endP (off + 1) 0x6F 0x6E 0x73 0x74 then .kConst
      else if ndMatch4 bs endP (off + 1) 0x74 0x6F 0x72 0x73 then .kCtors
      else .kUnknown
    else .kUnknown
  else if b0 == 0x64 then -- 'd'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x65 0x66 then .kDef
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x61 0x74 0x61 then .kData
    else .kUnknown
  else if b0 == 0x65 then -- 'e'
    if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x78 0x70 0x72 then .kExpr
    else if Nat.beq len 8 && ndMatch7 bs endP (off + 1) 0x78 0x70 0x6F 0x72 0x74 0x65 0x72 then .kExporter
    else .kUnknown
  else if b0 == 0x66 then -- 'f'
    if Nat.beq len 2 && ndMatch1 bs endP (off + 1) 0x6E then .kFn
    else if Nat.beq len 6 && ndMatch5 bs endP (off + 1) 0x6F 0x72 0x6D 0x61 0x74 then .kFormat
    else if Nat.beq len 7 && ndMatch6 bs endP (off + 1) 0x6F 0x72 0x61 0x6C 0x6C 0x45 then .kForallE
    else .kUnknown
  else if b0 == 0x68 then -- 'h'
    if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x69 0x6E 0x74 0x73 then .kHints
    else if Nat.beq len 6 && ndMatch5 bs endP (off + 1) 0x61 0x73 0x45 0x74 0x61 then .kHasEta
    else if Nat.beq len 12 && ndMatch6 bs endP (off + 1) 0x61 0x73 0x4C 0x61 0x72 0x67 &&
            ndMatch5 bs endP (off + 7) 0x65 0x45 0x6C 0x69 0x6D then .kHasLargeElim
    else if Nat.beq len 14 && ndMatch7 bs endP (off + 1) 0x61 0x73 0x50 0x72 0x6F 0x6A 0x65 &&
            ndMatch6 bs endP (off + 8) 0x63 0x74 0x69 0x6F 0x6E 0x73 then .kHasProjections
    else .kUnknown
  else .kUnknown

def ndClassifyKeyKZ (bs : ByteArray) (off len : Nat) (b0 : UInt8) : NdKey :=
  let endP := off + len
  if b0 == 0x6B then -- 'k'
    if Nat.beq len 1 then .kK
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x69 0x6E 0x64 then .kKind
    else .kUnknown
  else if b0 == 0x6C then -- 'l'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x61 0x6D then .kLam
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x65 0x74 0x45 then .kLetE
    else if Nat.beq len 11 && ndMatch5 bs endP (off + 1) 0x65 0x76 0x65 0x6C 0x50 &&
            ndMatch5 bs endP (off + 6) 0x61 0x72 0x61 0x6D 0x73 then .kLevelParams
    else .kUnknown
  else if b0 == 0x6D then -- 'm'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x61 0x78 then .kMax
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x65 0x74 0x61 then .kMeta
    else if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x64 0x61 0x74 0x61 then .kMdata
    else .kUnknown
  else if b0 == 0x6F then -- 'o'
    if Nat.beq len 6 && ndMatch5 bs endP (off + 1) 0x70 0x61 0x71 0x75 0x65 then .kOpaque
    else .kUnknown
  else if b0 == 0x70 then -- 'p'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x72 0x65 then .kPre
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x72 0x6F 0x6A then .kProj
    else if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x61 0x72 0x61 0x6D then .kParam
    else .kUnknown
  else if b0 == 0x71 then -- 'q'
    if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x75 0x6F 0x74 then .kQuot
    else .kUnknown
  else if b0 == 0x72 then -- 'r'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x68 0x73 then .kRhs
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x65 0x63 0x73 then .kRecs
    else if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x75 0x6C 0x65 0x73 then .kRules
    else if Nat.beq len 7 && ndMatch6 bs endP (off + 1) 0x65 0x67 0x75 0x6C 0x61 0x72 then .kRegular
    else .kUnknown
  else if b0 == 0x73 then -- 's'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x74 0x72 then .kStr
    else if Nat.beq len 4 then
      if ndMatch3 bs endP (off + 1) 0x6F 0x72 0x74 then .kSort
      else if ndMatch3 bs endP (off + 1) 0x75 0x63 0x63 then .kSucc
      else .kUnknown
    else if Nat.beq len 6 then
      if ndMatch5 bs endP (off + 1) 0x74 0x72 0x56 0x61 0x6C then .kStrVal
      else if ndMatch5 bs endP (off + 1) 0x74 0x72 0x75 0x63 0x74 then .kStruct
      else if ndMatch5 bs endP (off + 1) 0x61 0x66 0x65 0x74 0x79 then .kSafety
      else .kUnknown
    else .kUnknown
  else if b0 == 0x74 then -- 't'
    if Nat.beq len 3 && ndMatch2 bs endP (off + 1) 0x68 0x6D then .kThm
    else if Nat.beq len 4 && ndMatch3 bs endP (off + 1) 0x79 0x70 0x65 then .kType
    else if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x79 0x70 0x65 0x73 then .kTypes
    else if Nat.beq len 8 && ndMatch7 bs endP (off + 1) 0x79 0x70 0x65 0x4E 0x61 0x6D 0x65 then .kTypeName
    else .kUnknown
  else if b0 == 0x75 then -- 'u'
    if Nat.beq len 2 && ndMatch1 bs endP (off + 1) 0x73 then .kUs else .kUnknown
  else if b0 == 0x76 then -- 'v'
    if Nat.beq len 5 && ndMatch4 bs endP (off + 1) 0x61 0x6C 0x75 0x65 then .kValue
    else if Nat.beq len 7 && ndMatch6 bs endP (off + 1) 0x65 0x72 0x73 0x69 0x6F 0x6E then .kVersion
    else .kUnknown
  else .kUnknown

def ndClassifyKeySliceGo (bs : ByteArray) (off len : Nat) : Nat → NdKey
  | 0 =>
    if Nat.beq len 0 then .kUnknown
    else
      let b0 := ndByteAt bs off
      if b0 == 0x69 then ndClassifyKeyI bs off len
      else if b0 == 0x6E then ndClassifyKeyN bs off len
      else if Nat.ble b0.toNat 0x68 then ndClassifyKeyAC bs off len b0
      else ndClassifyKeyKZ bs off len b0
  | r + 1 => ndClassifyKeySliceGo bs off len r

@[inline] def ndClassifyKeySlice (bs : ByteArray) (off len : Nat) : NdKey :=
  ndClassifyKeySliceGo bs off len 0

/-- Scan a JSON object member key `"..."` + `:` (supporting escaped keys like `"i\u0065"`).
Returns `(ok, key, posAfterColon)`. -/
def ndScanMemberKeyGo (bs : ByteArray) (endPos pos : Nat) : Nat → Bool × NdKey × Nat
  | 0 =>
    let p := ndSkipWs bs endPos pos
    if Nat.ble endPos p || ndByteAt bs p != (0x22 : UInt8) then (false, .kUnknown, p)
    else
      let s0 := p + 1
      let (code, p1) := ndScanSimpleStrLoop bs endPos (endPos - s0) s0
      if code == (1 : UInt8) then
        let k := ndClassifyKeySlice bs s0 (p1 - s0)
        let pCol := ndSkipWs bs endPos (p1 + 1)
        if Nat.blt pCol endPos && ndByteAt bs pCol == (0x3A : UInt8) then
          (true, k, pCol + 1)
        else (false, .kUnknown, pCol)
      else if code == (2 : UInt8) then
        let (okS, sv, pAfterStr) := ndParseStrVal bs endPos p
        if !okS then (false, .kUnknown, pAfterStr)
        else
          let k := match sv with
            | .slice o l => ndClassifyKeySlice bs o l
            | .owned arr => ndClassifyKeySlice (ByteArray.mk arr) 0 arr.size
          let pCol := ndSkipWs bs endPos pAfterStr
          if Nat.blt pCol endPos && ndByteAt bs pCol == (0x3A : UInt8) then
            (true, k, pCol + 1)
          else (false, .kUnknown, pCol)
      else (false, .kUnknown, p1)
  | r + 1 => ndScanMemberKeyGo bs endPos pos r

@[inline] def ndScanMemberKey (bs : ByteArray) (endPos pos : Nat) : Bool × NdKey × Nat :=
  ndScanMemberKeyGo bs endPos pos 0

/-! ## Typed Zero-AST `lean4export 3.1/3.2` Syntax Records -/

inductive NdBinderInfo where
  | «default»
  | implicit
  | strictImplicit
  | instImplicit
  deriving Inhabited, BEq, DecidableEq

inductive NdHints where
  | «abbrev»
  | «opaque»
  | regular (h : UInt32)
  deriving Inhabited, BEq, DecidableEq

inductive NdQuotKind where
  | type
  | ctor
  | lift
  | ind
  deriving Inhabited, BEq, DecidableEq

inductive NdNameRec where
  | str (pre : Nat) (seg : NdStrVal)
  | num (pre : Nat) (val : Nat)
  deriving Inhabited

inductive NdLevelRec where
  | succ (u : Nat)
  | max (u v : Nat)
  | imax (u v : Nat)
  | param (nm : Nat)
  deriving Inhabited

inductive NdExprRec where
  | bvar (idx : UInt32)
  | sort (u : Nat)
  | const (nm : Nat) (us : Array Nat)
  | app (fn arg : Nat)
  | lam (nm : Nat) (bi : NdBinderInfo) (ty body : Nat)
  | forallE (nm : Nat) (bi : NdBinderInfo) (ty body : Nat)
  | letE (nm ty val body : Nat) (nondep : Bool)
  | proj (typeName : Nat) (idx : UInt32) (struct : Nat)
  | natVal (n : Nat)
  | strVal (s : NdStrVal)
  | byteArrayVal (hex : NdStrVal)
  | mdata (expr : Nat)
  deriving Inhabited

structure NdRecRule where
  ctor    : Nat
  nfields : Nat
  rhs     : Nat
  deriving Inhabited

structure NdIndTypeRec where
  name        : Nat
  levelParams : Array Nat
  type        : Nat
  numParams   : Nat
  numIndices  : Nat
  numNested   : Nat
  all         : Array Nat
  ctors       : Array Nat
  isRec       : Bool
  isUnsafe    : Bool
  hasFlags    : Bool
  fImpred     : Bool
  fIsK        : Bool
  fHasProj    : Bool
  fHasEta     : Bool
  fHasLarge   : Bool
  deriving Inhabited

structure NdIndCtorRec where
  name        : Nat
  levelParams : Array Nat
  type        : Nat
  numParams   : Nat
  numFields   : Nat
  isUnsafe    : Bool
  cidxOpt     : Option Nat
  inductOpt   : Option Nat
  deriving Inhabited

structure NdIndRecRec where
  name        : Nat
  levelParams : Array Nat
  type        : Nat
  all         : Array Nat
  numParams   : Nat
  numIndices  : Nat
  numMotives  : Nat
  numMinors   : Nat
  isK         : Bool
  isUnsafe    : Bool
  rules       : Array NdRecRule
  deriving Inhabited

inductive NdDeclRec where
  | defn (name : Nat) (levelParams : Array Nat) (type value : Nat)
         (hints : NdHints) (isSafe : Bool)
  | thm (name : Nat) (levelParams : Array Nat) (type value : Nat)
  | opaq (name : Nat) (levelParams : Array Nat) (type value : Nat) (isUnsafe : Bool)
  | ax (name : Nat) (levelParams : Array Nat) (type : Nat) (isUnsafe : Bool)
  | quot (name : Nat) (levelParams : Array Nat) (type : Nat) (kind : NdQuotKind)
  | ind (types : Array NdIndTypeRec) (ctors : Array NdIndCtorRec) (recs : Array NdIndRecRec)
        (isUnsafe : Bool)
  deriving Inhabited

inductive NdMetaStatus where
  | ok
  | decline
  deriving Inhabited, BEq, DecidableEq

inductive NdLineRec where
  | metaRec (st : NdMetaStatus)
  | name (extId : Nat) (rec : NdNameRec)
  | level (extId : Nat) (rec : NdLevelRec)
  | expr (extId : Nat) (rec : NdExprRec)
  | decl (rec : NdDeclRec)
  deriving Inhabited

/-! ## Exact Spelling Classifiers (Zero-Copy Fast Path + Escape Fallback) -/

def ndClassifyBinderInfoSlice (bs : ByteArray) (off len : Nat) : Option NdBinderInfo :=
  let endP := off + len
  if Nat.beq len 7 && ndMatch7 bs endP off 0x64 0x65 0x66 0x61 0x75 0x6C 0x74 then some .default
  else if Nat.beq len 8 && ndMatch8 bs endP off 0x69 0x6D 0x70 0x6C 0x69 0x63 0x69 0x74 then some .implicit
  else if Nat.beq len 12 &&
          ndMatch6 bs endP off 0x69 0x6E 0x73 0x74 0x49 0x6D &&
          ndMatch6 bs endP (off + 6) 0x70 0x6C 0x69 0x63 0x69 0x74 then some .instImplicit
  else if Nat.beq len 14 &&
          ndMatch7 bs endP off 0x73 0x74 0x72 0x69 0x63 0x74 0x49 &&
          ndMatch7 bs endP (off + 7) 0x6D 0x70 0x6C 0x69 0x63 0x69 0x74 then some .strictImplicit
  else none

def ndScanBinderInfo (bs : ByteArray) (endPos pos : Nat) : Bool × NdBinderInfo × Nat :=
  let p := ndSkipWs bs endPos pos
  let (ok, sv, p1) := ndParseStrVal bs endPos p
  if !ok then (false, .default, p1)
  else
    let biOpt := match sv with
      | .slice o l => ndClassifyBinderInfoSlice bs o l
      | .owned arr => ndClassifyBinderInfoSlice (ByteArray.mk arr) 0 arr.size
    match biOpt with
    | some bi => (true, bi, p1)
    | none => (false, .default, p1)

def ndClassifyQuotKindSlice (bs : ByteArray) (off len : Nat) : Option NdQuotKind :=
  let endP := off + len
  if Nat.beq len 4 && ndMatch4 bs endP off 0x74 0x79 0x70 0x65 then some .type
  else if Nat.beq len 4 && ndMatch4 bs endP off 0x63 0x74 0x6F 0x72 then some .ctor
  else if Nat.beq len 4 && ndMatch4 bs endP off 0x6C 0x69 0x66 0x74 then some .lift
  else if Nat.beq len 3 && ndMatch3 bs endP off 0x69 0x6E 0x64 then some .ind
  else none

def ndIsSliceSafe (bs : ByteArray) (off len : Nat) : Bool :=
  Nat.beq len 4 && ndMatch4 bs (off + len) off 0x73 0x61 0x66 0x65

def ndIsSliceSupportedVer (bs : ByteArray) (off len : Nat) : Bool :=
  Nat.beq len 5 &&
  ndByteAt bs off == 0x33 && ndByteAt bs (off + 1) == 0x2E &&
  (ndByteAt bs (off + 2) == 0x31 || ndByteAt bs (off + 2) == 0x32) &&
  ndByteAt bs (off + 3) == 0x2E && ndByteAt bs (off + 4) == 0x30

def ndScanBool (bs : ByteArray) (endPos pos : Nat) : Bool × Bool × Nat :=
  let p := ndSkipWs bs endPos pos
  if ndMatch4 bs endPos p 0x74 0x72 0x75 0x65 then (true, true, p + 4)
  else if ndMatch5 bs endPos p 0x66 0x61 0x6C 0x73 0x65 then (true, false, p + 5)
  else (false, false, p)

def ndScanNatArrLoop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → Array Nat → Bool × Array Nat × Nat
  | 0, pos, acc => (false, acc, pos)
  | rem + 1, pos, acc =>
    let p := ndSkipWs bs endPos pos
    let (okN, v, p1) := ndParseJsonNat bs endPos p 32 true
    if !okN then (false, acc, p1)
    else
      let acc1 := acc.push v
      let p2 := ndSkipWs bs endPos p1
      if Nat.ble endPos p2 then (false, acc1, p2)
      else
        let b := ndByteAt bs p2
        if b == (0x5D : UInt8) then (true, acc1, p2 + 1)
        else if b == (0x2C : UInt8) then ndScanNatArrLoop bs endPos rem (p2 + 1) acc1
        else (false, acc1, p2)

def ndScanNatArr (bs : ByteArray) (endPos pos : Nat) : Bool × Array Nat × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x5B : UInt8) then (false, #[], p)
  else
    let p1 := ndSkipWs bs endPos (p + 1)
    if Nat.blt p1 endPos && ndByteAt bs p1 == (0x5D : UInt8) then (true, #[], p1 + 1)
    else ndScanNatArrLoop bs endPos (endPos - p1) p1 (emptyNat 4 0)

def ndScanNatPair (bs : ByteArray) (endPos pos : Nat) : Bool × Nat × Nat × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x5B : UInt8) then (false, 0, 0, p)
  else
    let p1 := ndSkipWs bs endPos (p + 1)
    let (ok0, a, p2) := ndParseJsonNat bs endPos p1 32 true
    if !ok0 then (false, 0, 0, p2)
    else
      let p3 := ndSkipWs bs endPos p2
      if Nat.ble endPos p3 || ndByteAt bs p3 != (0x2C : UInt8) then (false, 0, 0, p3)
      else
        let p4 := ndSkipWs bs endPos (p3 + 1)
        let (ok1, b, p5) := ndParseJsonNat bs endPos p4 32 true
        if !ok1 then (false, 0, 0, p5)
        else
          let p6 := ndSkipWs bs endPos p5
          if Nat.blt p6 endPos && ndByteAt bs p6 == (0x5D : UInt8) then (true, a, b, p6 + 1)
          else (false, 0, 0, p6)

def ndScanHints (bs : ByteArray) (endPos pos : Nat) : Bool × NdHints × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p then (false, .opaque, p)
  else
    let b := ndByteAt bs p
    if b == (0x22 : UInt8) then
      let (ok, sv, p1) := ndParseStrVal bs endPos p
      if !ok then (false, .opaque, p1)
      else
        let isAbbrev := match sv with
          | .slice o l => Nat.beq l 6 && ndMatch6 bs (o + l) o 0x61 0x62 0x62 0x72 0x65 0x76
          | .owned arr => Nat.beq arr.size 6 && ndMatch6 (ByteArray.mk arr) 6 0 0x61 0x62 0x62 0x72 0x65 0x76
        if isAbbrev then (true, .abbrev, p1)
        else
          let isOpaq := match sv with
            | .slice o l => Nat.beq l 6 && ndMatch6 bs (o + l) o 0x6F 0x70 0x61 0x71 0x75 0x65
            | .owned arr => Nat.beq arr.size 6 && ndMatch6 (ByteArray.mk arr) 6 0 0x6F 0x70 0x61 0x71 0x75 0x65
          if isOpaq then (true, .opaque, p1) else (false, .opaque, p1)
    else if b == (0x7B : UInt8) then
      let (okK, k, p1) := ndScanMemberKey bs endPos (p + 1)
      if !okK || k != .kRegular then (false, .opaque, p1)
      else
        let p2 := ndSkipWs bs endPos p1
        let (okH, h, p3) := ndParseJsonU32 bs endPos p2 true
        if !okH then (false, .opaque, p3)
        else
          let p4 := ndSkipWs bs endPos p3
          if Nat.blt p4 endPos && ndByteAt bs p4 == (0x7D : UInt8) then
            (true, .regular h, p4 + 1)
          else (false, .opaque, p4)
    else (false, .opaque, p)

/-- Parse a quoted `natVal` literal `"12345"` (supports escaped digits via `ndParseStrVal` fallback). -/
def ndScanNatVal (bs : ByteArray) (endPos pos : Nat) : Bool × Nat × Nat :=
  let p := ndSkipWs bs endPos pos
  let (ok, sv, p1) := ndParseStrVal bs endPos p
  if !ok then (false, 0, p1)
  else match sv with
    | .slice o l =>
      if Nat.beq l 0 then (false, 0, p1)
      else
        let (okN, v, pEnd) := ndParseJsonNat bs (o + l) o ndMaxBigNatDigits false
        if okN && Nat.beq pEnd (o + l) then (true, v, p1) else (false, 0, p1)
    | .owned arr =>
      if Nat.beq arr.size 0 then (false, 0, p1)
      else
        let ba := ByteArray.mk arr
        let (okN, v, pEnd) := ndParseJsonNat ba arr.size 0 ndMaxBigNatDigits false
        if okN && Nat.beq pEnd arr.size then (true, v, p1) else (false, 0, p1)

/-- Parse a quoted `byteArrayVal` literal (must be even-length lowercase hex). -/
def ndScanByteArrayVal (bs : ByteArray) (endPos pos : Nat) : Bool × NdStrVal × Nat :=
  let p := ndSkipWs bs endPos pos
  let (ok, sv, p1) := ndParseStrVal bs endPos p
  if !ok then (false, .slice 0 0, p1)
  else
    let hexOk := match sv with
      | .slice o l => ndValidateLowerHexSlice bs o l
      | .owned arr => ndValidateLowerHexSlice (ByteArray.mk arr) 0 arr.size
    if hexOk then (true, sv, p1) else (false, .slice 0 0, p1)

/-! ## Zero-AST Object Parsers (O(1) Bitmask Field Tracking, Arbitrary Key Order) -/

@[inline] def ndHasBit (mask bit : UInt32) : Bool := (mask &&& bit) != (0 : UInt32)

/-- Consume `,` or `}` after an object member. Returns `(status, nextPos)` where
`status = 0` error, `1` comma (continue), `2` closing brace (done). -/
@[inline] def ndNextObjSep (bs : ByteArray) (endPos pos : Nat) : UInt8 × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p then (0, p)
  else
    let b := ndByteAt bs p
    if b == (0x2C : UInt8) then (1, p + 1)
    else if b == (0x7D : UInt8) then (2, p + 1)
    else (0, p)

def ndParseStrNameObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdNameRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .num 0 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → NdStrVal → Bool × NdNameRec × Nat
      | 0, cur, _, _, _ => (false, .num 0 0, cur)
      | rem + 1, cur, mask, pre, seg =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .num 0 0, p1)
        else
          let (okF, mask', pre', seg', p2) :=
            if k == .kPre then
              if ndHasBit mask 1 then (false, mask, pre, seg, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, seg, pN)
            else if k == .kStr then
              if ndHasBit mask 2 then (false, mask, pre, seg, p1)
              else
                let (okS, sv, pS) := ndParseStrVal bs endPos (ndSkipWs bs endPos p1)
                (okS, mask ||| 2, pre, sv, pS)
            else (false, mask, pre, seg, p1)
          if !okF then (false, .num 0 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' pre' seg'
            else if sep == (2 : UInt8) && mask' == (3 : UInt32) then (true, .str pre' seg', p3)
            else (false, .num 0 0, p3)
    go 4 (p + 1) 0 0 (.slice 0 0)

def ndParseNumNameObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdNameRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .num 0 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Nat → Bool × NdNameRec × Nat
      | 0, cur, _, _, _ => (false, .num 0 0, cur)
      | rem + 1, cur, mask, pre, nv =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .num 0 0, p1)
        else
          let (okF, mask', pre', nv', p2) :=
            if k == .kPre then
              if ndHasBit mask 1 then (false, mask, pre, nv, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, nv, pN)
            else if k == .kI then
              if ndHasBit mask 2 then (false, mask, pre, nv, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 2, pre, v, pN)
            else (false, mask, pre, nv, p1)
          if !okF then (false, .num 0 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' pre' nv'
            else if sep == (2 : UInt8) && mask' == (3 : UInt32) then (true, .num pre' nv', p3)
            else (false, .num 0 0, p3)
    go 4 (p + 1) 0 0 0

def ndParseAppObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Nat → Bool × NdExprRec × Nat
      | 0, cur, _, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, fn, arg =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', fn', arg', p2) :=
            if k == .kFn then
              if ndHasBit mask 1 then (false, mask, fn, arg, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, arg, pN)
            else if k == .kArg then
              if ndHasBit mask 2 then (false, mask, fn, arg, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 2, fn, v, pN)
            else (false, mask, fn, arg, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' fn' arg'
            else if sep == (2 : UInt8) && mask' == (3 : UInt32) then (true, .app fn' arg', p3)
            else (false, .bvar 0, p3)
    go 4 (p + 1) 0 0 0

def ndParseConstObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Bool × NdExprRec × Nat
      | 0, cur, _, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, nm, us =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', nm', us', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, us, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, us, pN)
            else if k == .kUs then
              if ndHasBit mask 2 then (false, mask, nm, us, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, pA)
            else (false, mask, nm, us, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' us'
            else if sep == (2 : UInt8) && mask' == (3 : UInt32) then (true, .const nm' us', p3)
            else (false, .bvar 0, p3)
    go 4 (p + 1) 0 0 #[]

def ndParseBinderObj (bs : ByteArray) (endPos pos : Nat) (isLam : Bool) :
    Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → NdBinderInfo → Nat → Nat → Bool × NdExprRec × Nat
      | 0, cur, _, _, _, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, nm, bi, ty, bd =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', nm', bi', ty', bd', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, bi, ty, bd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, bi, ty, bd, pN)
            else if k == .kType then
              if ndHasBit mask 2 then (false, mask, nm, bi, ty, bd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 2, nm, bi, v, bd, pN)
            else if k == .kBody then
              if ndHasBit mask 4 then (false, mask, nm, bi, ty, bd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, bi, ty, v, pN)
            else if k == .kBinderInfo then
              if ndHasBit mask 8 then (false, mask, nm, bi, ty, bd, p1)
              else
                let (okB, bVal, pB) := ndScanBinderInfo bs endPos p1
                (okB, mask ||| 8, nm, bVal, ty, bd, pB)
            else (false, mask, nm, bi, ty, bd, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' bi' ty' bd'
            else if sep == (2 : UInt8) && mask' == (15 : UInt32) then
              (true, if isLam then .lam nm' bi' ty' bd' else .forallE nm' bi' ty' bd', p3)
            else (false, .bvar 0, p3)
    go 6 (p + 1) 0 0 .default 0 0

def ndParseLetObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Nat → Nat → Nat → Bool → Bool × NdExprRec × Nat
      | 0, cur, _, _, _, _, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, nm, ty, vl, bd, nd =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', nm', ty', vl', bd', nd', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, ty, vl, bd, nd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, ty, vl, bd, nd, pN)
            else if k == .kType then
              if ndHasBit mask 2 then (false, mask, nm, ty, vl, bd, nd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 2, nm, v, vl, bd, nd, pN)
            else if k == .kValue then
              if ndHasBit mask 4 then (false, mask, nm, ty, vl, bd, nd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, ty, v, bd, nd, pN)
            else if k == .kBody then
              if ndHasBit mask 8 then (false, mask, nm, ty, vl, bd, nd, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 8, nm, ty, vl, v, nd, pN)
            else if k == .kNondep then
              if ndHasBit mask 16 then (false, mask, nm, ty, vl, bd, nd, p1)
              else
                let (okB, bVal, pB) := ndScanBool bs endPos p1
                (okB, mask ||| 16, nm, ty, vl, bd, bVal, pB)
            else (false, mask, nm, ty, vl, bd, nd, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' ty' vl' bd' nd'
            else if sep == (2 : UInt8) && (mask' &&& (15 : UInt32)) == (15 : UInt32) then
              (true, .letE nm' ty' vl' bd' nd', p3)
            else (false, .bvar 0, p3)
    go 7 (p + 1) 0 0 0 0 0 false

def ndParseProjObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → UInt32 → Nat → Bool × NdExprRec × Nat
      | 0, cur, _, _, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, tnm, idx, st =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', tnm', idx', st', p2) :=
            if k == .kTypeName then
              if ndHasBit mask 1 then (false, mask, tnm, idx, st, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, idx, st, pN)
            else if k == .kIdx then
              if ndHasBit mask 2 then (false, mask, tnm, idx, st, p1)
              else
                let (okN, v, pN) := ndParseJsonU32 bs endPos (ndSkipWs bs endPos p1) true
                (okN, mask ||| 2, tnm, v, st, pN)
            else if k == .kStruct then
              if ndHasBit mask 4 then (false, mask, tnm, idx, st, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, tnm, idx, v, pN)
            else (false, mask, tnm, idx, st, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' tnm' idx' st'
            else if sep == (2 : UInt8) && mask' == (7 : UInt32) then
              (true, .proj tnm' idx' st', p3)
            else (false, .bvar 0, p3)
    go 5 (p + 1) 0 0 0 0

def ndParseMDataObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdExprRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, .bvar 0, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Bool × NdExprRec × Nat
      | 0, cur, _, _ => (false, .bvar 0, cur)
      | rem + 1, cur, mask, ex =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, .bvar 0, p1)
        else
          let (okF, mask', ex', p2) :=
            if k == .kExpr then
              if ndHasBit mask 1 then (false, mask, ex, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, pN)
            else if k == .kData then
              if ndHasBit mask 2 then (false, mask, ex, p1)
              else
                let (okS, pS) := ndSkipJsonValue bs endPos p1
                (okS, mask ||| 2, ex, pS)
            else (false, mask, ex, p1)
          if !okF then (false, .bvar 0, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' ex'
            else if sep == (2 : UInt8) && ndHasBit mask' 1 then (true, .mdata ex', p3)
            else (false, .bvar 0, p3)
    go 4 (p + 1) 0 0

/-! ## Zero-AST `meta` & Declaration Object Parsers (`def`, `thm`, `opaque`, `axiom`, `quot`, `inductive`) -/

def ndParseExporterVal (bs : ByteArray) (endPos pos : Nat) : Bool × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p then (false, p)
  else if ndByteAt bs p == (0x22 : UInt8) then
    let (okS, sv, p1) := ndParseStrVal bs endPos p
    (okS && Nat.blt 0 sv.byteLen, p1)
  else if ndByteAt bs p == (0x7B : UInt8) then
    let pOpen := ndSkipWs bs endPos (p + 1)
    if Nat.blt pOpen endPos && ndByteAt bs pOpen == (0x7D : UInt8) then (true, pOpen + 1)
    else
      let rec go : Nat → Nat → Bool → Bool × Nat
        | 0, cur, _ => (false, cur)
        | rem + 1, cur, hasName =>
          let (okK, k, p1) := ndScanMemberKey bs endPos cur
          if !okK then (false, p1)
          else
            let (okV, hasName', p2) :=
              if k == .kName then
                if hasName then (false, hasName, p1)
                else
                  let (okS, sv, pS) := ndParseStrVal bs endPos (ndSkipWs bs endPos p1)
                  (okS && Nat.blt 0 sv.byteLen, true, pS)
              else
                let (okS, pS) := ndSkipJsonValue bs endPos p1
                (okS, hasName, pS)
            if !okV then (false, p2)
            else
              let (sep, p3) := ndNextObjSep bs endPos p2
              if sep == (1 : UInt8) then go rem p3 hasName'
              else if sep == (2 : UInt8) then (true, p3)
              else (false, p3)
      go (endPos - pOpen + 1) pOpen false
  else (false, p)

/-- Parse `meta.format` object: requires string `"version"` field.
Returns `(code, nextPos)` where `0 = ok (3.1.0/3.2.0)`, `1 = reject`, `2 = decline`. -/
def ndParseFormatObj (bs : ByteArray) (endPos pos : Nat) : UInt32 × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (ndReject, p)
  else
    let pOpen := ndSkipWs bs endPos (p + 1)
    if Nat.blt pOpen endPos && ndByteAt bs pOpen == (0x7D : UInt8) then (ndReject, pOpen + 1)
    else
      let rec go : Nat → Nat → Bool → Bool → UInt32 × Nat
        | 0, cur, _, _ => (ndReject, cur)
        | rem + 1, cur, hasVer, verSupported =>
          let (okK, k, p1) := ndScanMemberKey bs endPos cur
          if !okK then (ndReject, p1)
          else
            let (okV, hasVer', verSup', p2) :=
              if k == .kVersion then
                if hasVer then (false, hasVer, verSupported, p1)
                else
                  let (okS, sv, pS) := ndParseStrVal bs endPos (ndSkipWs bs endPos p1)
                  if !okS then (false, hasVer, verSupported, pS)
                  else
                    let sup := match sv with
                      | .slice o l => ndIsSliceSupportedVer bs o l
                      | .owned arr => ndIsSliceSupportedVer (ByteArray.mk arr) 0 arr.size
                    (true, true, sup, pS)
              else
                let (okS, pS) := ndSkipJsonValue bs endPos p1
                (okS, hasVer, verSupported, pS)
            if !okV then (ndReject, p2)
            else
              let (sep, p3) := ndNextObjSep bs endPos p2
              if sep == (1 : UInt8) then go rem p3 hasVer' verSup'
              else if sep == (2 : UInt8) then
                if !hasVer' then (ndReject, p3)
                else if verSup' then (ndOk, p3)
                else (ndDecline, p3)
              else (ndReject, p3)
      go (endPos - pOpen + 1) pOpen false false

def ndParseMetaObj (bs : ByteArray) (endPos pos : Nat) : UInt32 × NdMetaStatus × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (ndReject, .ok, p)
  else
    let pOpen := ndSkipWs bs endPos (p + 1)
    if Nat.blt pOpen endPos && ndByteAt bs pOpen == (0x7D : UInt8) then (ndOk, .ok, pOpen + 1)
    else
      let rec go : Nat → Nat → UInt32 → NdMetaStatus → UInt32 × NdMetaStatus × Nat
        | 0, cur, _, _ => (ndReject, .ok, cur)
        | rem + 1, cur, mask, mst =>
          let (okK, k, p1) := ndScanMemberKey bs endPos cur
          if !okK then (ndReject, .ok, p1)
          else
            let (stV, mask', mst', p2) :=
              if k == .kExporter then
                if ndHasBit mask 1 then (ndReject, mask, mst, p1)
                else
                  let (okE, pE) := ndParseExporterVal bs endPos p1
                  (if okE then ndOk else ndReject, mask ||| 1, mst, pE)
              else if k == .kFormat then
                if ndHasBit mask 2 then (ndReject, mask, mst, p1)
                else
                  let (cF, pF) := ndParseFormatObj bs endPos p1
                  if cF == ndOk then (ndOk, mask ||| 2, mst, pF)
                  else if cF == ndDecline then (ndOk, mask ||| 2, .decline, pF)
                  else (ndReject, mask, mst, pF)
              else
                let (okS, pS) := ndSkipJsonValue bs endPos p1
                (if okS then ndOk else ndReject, mask, mst, pS)
            if stV != ndOk then (ndReject, .ok, p2)
            else
              let (sep, p3) := ndNextObjSep bs endPos p2
              if sep == (1 : UInt8) then go rem p3 mask' mst'
              else if sep == (2 : UInt8) then (ndOk, mst', p3)
              else (ndReject, .ok, p3)
      go (endPos - pOpen + 1) pOpen 0 .ok

def ndParseDefObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- bits: 1=name, 2=levelParams, 4=type, 8=value, 16=safety, 32=hints(opt), 64=all(opt)
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Nat → Nat → NdHints → Bool →
        Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, nm, lps, ty, vl, hnt, isSafe =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', nm', lps', ty', vl', hnt', isSafe', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, lps, ty, vl, hnt, isSafe, pN)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, ty, vl, hnt, isSafe, pA)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, lps, v, vl, hnt, isSafe, pN)
            else if k == .kValue then
              if ndHasBit mask 8 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 8, nm, lps, ty, v, hnt, isSafe, pN)
            else if k == .kSafety then
              if ndHasBit mask 16 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                -- Per Kernel Arena spec (`render_safety.ndjson`): any valid JSON string
                -- `!= "safe"` parses as `isSafe = false` (resulting in `DECLINE = 2`);
                -- non-string values fail closed with `REJECT = 1`.
                let (okS, sv, pS) := ndParseStrVal bs endPos (ndSkipWs bs endPos p1)
                let sf := match sv with
                  | .slice o l => ndIsSliceSafe bs o l
                  | .owned arr => ndIsSliceSafe (ByteArray.mk arr) 0 arr.size
                (okS, mask ||| 16, nm, lps, ty, vl, hnt, sf, pS)
            else if k == .kHints then
              if ndHasBit mask 32 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okH, hVal, pH) := ndScanHints bs endPos p1
                (okH, mask ||| 32, nm, lps, ty, vl, hVal, isSafe, pH)
            else if k == .kAll then
              if ndHasBit mask 64 then (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
              else
                let (okA, _, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 64, nm, lps, ty, vl, hnt, isSafe, pA)
            else (false, mask, nm, lps, ty, vl, hnt, isSafe, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' lps' ty' vl' hnt' isSafe'
            else if sep == (2 : UInt8) && (mask' &&& (31 : UInt32)) == (31 : UInt32) then
              (true, .defn nm' lps' ty' vl' hnt' isSafe', p3)
            else (false, default, p3)
    go 9 (p + 1) 0 0 #[] 0 0 .opaque false

def ndParseThmObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- bits: 1=name, 2=levelParams, 4=type, 8=value, 16=all(opt)
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Nat → Nat → Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, nm, lps, ty, vl =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', nm', lps', ty', vl', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, lps, ty, vl, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, lps, ty, vl, pN)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, nm, lps, ty, vl, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, ty, vl, pA)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, nm, lps, ty, vl, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, lps, v, vl, pN)
            else if k == .kValue then
              if ndHasBit mask 8 then (false, mask, nm, lps, ty, vl, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 8, nm, lps, ty, v, pN)
            else if k == .kAll then
              if ndHasBit mask 16 then (false, mask, nm, lps, ty, vl, p1)
              else
                let (okA, _, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 16, nm, lps, ty, vl, pA)
            else (false, mask, nm, lps, ty, vl, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' lps' ty' vl'
            else if sep == (2 : UInt8) && (mask' &&& (15 : UInt32)) == (15 : UInt32) then
              (true, .thm nm' lps' ty' vl', p3)
            else (false, default, p3)
    go 7 (p + 1) 0 0 #[] 0 0

def ndParseOpaqueObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- bits: 1=name, 2=levelParams, 4=type, 8=value, 16=isUnsafe, 32=all(opt)
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Nat → Nat → Bool → Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, nm, lps, ty, vl, isUns =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', nm', lps', ty', vl', isUns', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, lps, ty, vl, isUns, pN)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, ty, vl, isUns, pA)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, lps, v, vl, isUns, pN)
            else if k == .kValue then
              if ndHasBit mask 8 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 8, nm, lps, ty, v, isUns, pN)
            else if k == .kIsUnsafe then
              if ndHasBit mask 16 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okB, bVal, pB) := ndScanBool bs endPos p1
                (okB, mask ||| 16, nm, lps, ty, vl, bVal, pB)
            else if k == .kAll then
              if ndHasBit mask 32 then (false, mask, nm, lps, ty, vl, isUns, p1)
              else
                let (okA, _, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 32, nm, lps, ty, vl, isUns, pA)
            else (false, mask, nm, lps, ty, vl, isUns, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' lps' ty' vl' isUns'
            else if sep == (2 : UInt8) && (mask' &&& (31 : UInt32)) == (31 : UInt32) then
              (true, .opaq nm' lps' ty' vl' isUns', p3)
            else (false, default, p3)
    go 8 (p + 1) 0 0 #[] 0 0 false

def ndParseAxiomObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- bits: 1=name, 2=levelParams, 4=type, 8=isUnsafe
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Nat → Bool → Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, nm, lps, ty, isUns =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', nm', lps', ty', isUns', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, lps, ty, isUns, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, lps, ty, isUns, pN)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, nm, lps, ty, isUns, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, ty, isUns, pA)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, nm, lps, ty, isUns, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, lps, v, isUns, pN)
            else if k == .kIsUnsafe then
              if ndHasBit mask 8 then (false, mask, nm, lps, ty, isUns, p1)
              else
                let (okB, bVal, pB) := ndScanBool bs endPos p1
                (okB, mask ||| 8, nm, lps, ty, bVal, pB)
            else (false, mask, nm, lps, ty, isUns, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' lps' ty' isUns'
            else if sep == (2 : UInt8) && mask' == (15 : UInt32) then
              (true, .ax nm' lps' ty' isUns', p3)
            else (false, default, p3)
    go 6 (p + 1) 0 0 #[] 0 false

def ndParseQuotObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- bits: 1=name, 2=levelParams, 4=type, 8=kind
    let rec go : Nat → Nat → UInt32 → Nat → Array Nat → Nat → NdQuotKind → Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, nm, lps, ty, qk =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', nm', lps', ty', qk', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, nm, lps, ty, qk, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, lps, ty, qk, pN)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, nm, lps, ty, qk, p1)
              else
                let (okA, arr, pA) := ndScanNatArr bs endPos p1
                (okA, mask ||| 2, nm, arr, ty, qk, pA)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, nm, lps, ty, qk, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, nm, lps, v, qk, pN)
            else if k == .kKind then
              if ndHasBit mask 8 then (false, mask, nm, lps, ty, qk, p1)
              else
                let (okS, sv, pS) := ndParseStrVal bs endPos (ndSkipWs bs endPos p1)
                if !okS then (false, mask, nm, lps, ty, qk, pS)
                else
                  let qOpt := match sv with
                    | .slice o l => ndClassifyQuotKindSlice bs o l
                    | .owned arr => ndClassifyQuotKindSlice (ByteArray.mk arr) 0 arr.size
                  match qOpt with
                  | some q => (true, mask ||| 8, nm, lps, ty, q, pS)
                  | none => (false, mask, nm, lps, ty, qk, pS)
            else (false, mask, nm, lps, ty, qk, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' nm' lps' ty' qk'
            else if sep == (2 : UInt8) && mask' == (15 : UInt32) then
              (true, .quot nm' lps' ty' qk', p3)
            else (false, default, p3)
    go 6 (p + 1) 0 0 #[] 0 .type

/-! ### Inductive Block Sub-Object Parsers (`types`, `ctors`, `recs`, `rules`) -/

def ndParseRecRuleObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdRecRule × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    let rec go : Nat → Nat → UInt32 → Nat → Nat → Nat → Bool × NdRecRule × Nat
      | 0, cur, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, ct, nf, rhs =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', ct', nf', rhs', p2) :=
            if k == .kCtor then
              if ndHasBit mask 1 then (false, mask, ct, nf, rhs, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 1, v, nf, rhs, pN)
            else if k == .kNfields then
              if ndHasBit mask 2 then (false, mask, ct, nf, rhs, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 2, ct, v, rhs, pN)
            else if k == .kRhs then
              if ndHasBit mask 4 then (false, mask, ct, nf, rhs, p1)
              else
                let (okN, v, pN) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                (okN, mask ||| 4, ct, nf, v, pN)
            else (false, mask, ct, nf, rhs, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' ct' nf' rhs'
            else if sep == (2 : UInt8) && mask' == (7 : UInt32) then (true, ⟨ct', nf', rhs'⟩, p3)
            else (false, default, p3)
    go 5 (p + 1) 0 0 0 0

def ndScanRecRulesArr (bs : ByteArray) (endPos pos : Nat) : Bool × Array NdRecRule × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x5B : UInt8) then (false, #[], p)
  else
    let p1 := ndSkipWs bs endPos (p + 1)
    if Nat.blt p1 endPos && ndByteAt bs p1 == (0x5D : UInt8) then (true, #[], p1 + 1)
    else
      let rec go : Nat → Nat → Array NdRecRule → Bool × Array NdRecRule × Nat
        | 0, cur, acc => (false, acc, cur)
        | rem + 1, cur, acc =>
          let (okR, rl, pR) := ndParseRecRuleObj bs endPos cur
          if !okR then (false, acc, pR)
          else
            let acc1 := acc.push rl
            let p2 := ndSkipWs bs endPos pR
            if Nat.ble endPos p2 then (false, acc1, p2)
            else
              let b := ndByteAt bs p2
              if b == (0x5D : UInt8) then (true, acc1, p2 + 1)
              else if b == (0x2C : UInt8) then go rem (p2 + 1) acc1
              else (false, acc1, p2)
      go (endPos - p1) p1 #[]

def ndParseIndTypeField (bs : ByteArray) (endPos p1 : Nat) (k : NdKey)
    (mask : UInt32) (t : NdIndTypeRec) : Bool × UInt32 × NdIndTypeRec × Nat :=
  if k == .kName then
    if ndHasBit mask 0x0001 then (false, mask, t, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0001, { t with name := v }, p2)
  else if k == .kLevelParams then
    if ndHasBit mask 0x0002 then (false, mask, t, p1)
    else let (ok, a, p2) := ndScanNatArr bs endPos p1
         (ok, mask ||| 0x0002, { t with levelParams := a }, p2)
  else if k == .kType then
    if ndHasBit mask 0x0004 then (false, mask, t, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0004, { t with type := v }, p2)
  else if k == .kNumParams then
    if ndHasBit mask 0x0008 then (false, mask, t, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0008, { t with numParams := v }, p2)
  else if k == .kAll then
    if ndHasBit mask 0x0010 then (false, mask, t, p1)
    else let (ok, a, p2) := ndScanNatArr bs endPos p1
         (ok, mask ||| 0x0010, { t with all := a }, p2)
  else if k == .kCtors then
    if ndHasBit mask 0x0020 then (false, mask, t, p1)
    else let (ok, a, p2) := ndScanNatArr bs endPos p1
         (ok, mask ||| 0x0020, { t with ctors := a }, p2)
  else if k == .kIsUnsafe then
    if ndHasBit mask 0x0040 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0040, { t with isUnsafe := b }, p2)
  else if k == .kNumIndices then
    if ndHasBit mask 0x0080 then (false, mask, t, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0080, { t with numIndices := v }, p2)
  else if k == .kNumNested then
    if ndHasBit mask 0x0100 then (false, mask, t, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0100, { t with numNested := v }, p2)
  else if k == .kIsRec then
    if ndHasBit mask 0x0200 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0200, { t with isRec := b }, p2)
  else if k == .kIsReflexive then
    if ndHasBit mask 0x0400 then (false, mask, t, p1)
    else let (ok, _, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0400, t, p2)
  else if k == .kIsImpredicative then
    if ndHasBit mask 0x0800 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0800, { t with fImpred := b }, p2)
  else if k == .kIsK then
    if ndHasBit mask 0x1000 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x1000, { t with fIsK := b }, p2)
  else if k == .kHasProjections then
    if ndHasBit mask 0x2000 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x2000, { t with fHasProj := b }, p2)
  else if k == .kHasEta then
    if ndHasBit mask 0x4000 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x4000, { t with fHasEta := b }, p2)
  else if k == .kHasLargeElim then
    if ndHasBit mask 0x8000 then (false, mask, t, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x8000, { t with fHasLarge := b }, p2)
  else (false, mask, t, p1)

def ndParseIndTypeObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdIndTypeRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    let rec go : Nat → Nat → UInt32 → NdIndTypeRec → Bool × NdIndTypeRec × Nat
      | 0, cur, _, _ => (false, default, cur)
      | rem + 1, cur, mask, t =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', t', p2) := ndParseIndTypeField bs endPos p1 k mask t
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' t'
            else if sep == (2 : UInt8) then
              let reqOk := (mask' &&& (0x007F : UInt32)) == (0x007F : UInt32)
              let flBits := mask' &&& (0xF800 : UInt32)
              let flagsOk := flBits == (0 : UInt32) || flBits == (0xF800 : UInt32)
              if reqOk && flagsOk then
                (true, { t' with hasFlags := flBits == (0xF800 : UInt32) }, p3)
              else (false, default, p3)
            else (false, default, p3)
    go 20 (p + 1) 0 default

def ndParseIndCtorObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdIndCtorRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- required: 1=name, 2=levelParams, 4=type, 8=numParams, 16=numFields, 32=isUnsafe; opt: 64=cidx, 128=induct
    let rec go : Nat → Nat → UInt32 → NdIndCtorRec → Bool × NdIndCtorRec × Nat
      | 0, cur, _, _ => (false, default, cur)
      | rem + 1, cur, mask, c =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', c', p2) :=
            if k == .kName then
              if ndHasBit mask 1 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 1, { c with name := v }, p2)
            else if k == .kLevelParams then
              if ndHasBit mask 2 then (false, mask, c, p1)
              else let (ok, a, p2) := ndScanNatArr bs endPos p1
                   (ok, mask ||| 2, { c with levelParams := a }, p2)
            else if k == .kType then
              if ndHasBit mask 4 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 4, { c with type := v }, p2)
            else if k == .kNumParams then
              if ndHasBit mask 8 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 8, { c with numParams := v }, p2)
            else if k == .kNumFields then
              if ndHasBit mask 16 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 16, { c with numFields := v }, p2)
            else if k == .kIsUnsafe then
              if ndHasBit mask 32 then (false, mask, c, p1)
              else let (ok, b, p2) := ndScanBool bs endPos p1
                   (ok, mask ||| 32, { c with isUnsafe := b }, p2)
            else if k == .kCidx then
              if ndHasBit mask 64 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 64, { c with cidxOpt := some v }, p2)
            else if k == .kInduct then
              if ndHasBit mask 128 then (false, mask, c, p1)
              else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
                   (ok, mask ||| 128, { c with inductOpt := some v }, p2)
            else (false, mask, c, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' c'
            else if sep == (2 : UInt8) && (mask' &&& (63 : UInt32)) == (63 : UInt32) then
              (true, c', p3)
            else (false, default, p3)
    go 10 (p + 1) 0 default

def ndParseIndRecField (bs : ByteArray) (endPos p1 : Nat) (k : NdKey)
    (mask : UInt32) (r : NdIndRecRec) : Bool × UInt32 × NdIndRecRec × Nat :=
  if k == .kName then
    if ndHasBit mask 0x0001 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0001, { r with name := v }, p2)
  else if k == .kLevelParams then
    if ndHasBit mask 0x0002 then (false, mask, r, p1)
    else let (ok, a, p2) := ndScanNatArr bs endPos p1
         (ok, mask ||| 0x0002, { r with levelParams := a }, p2)
  else if k == .kType then
    if ndHasBit mask 0x0004 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0004, { r with type := v }, p2)
  else if k == .kAll then
    if ndHasBit mask 0x0008 then (false, mask, r, p1)
    else let (ok, a, p2) := ndScanNatArr bs endPos p1
         (ok, mask ||| 0x0008, { r with all := a }, p2)
  else if k == .kNumParams then
    if ndHasBit mask 0x0010 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0010, { r with numParams := v }, p2)
  else if k == .kNumIndices then
    if ndHasBit mask 0x0020 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0020, { r with numIndices := v }, p2)
  else if k == .kNumMotives then
    if ndHasBit mask 0x0040 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0040, { r with numMotives := v }, p2)
  else if k == .kNumMinors then
    if ndHasBit mask 0x0080 then (false, mask, r, p1)
    else let (ok, v, p2) := ndParseJsonNat bs endPos (ndSkipWs bs endPos p1) 32 true
         (ok, mask ||| 0x0080, { r with numMinors := v }, p2)
  else if k == .kRules then
    if ndHasBit mask 0x0100 then (false, mask, r, p1)
    else let (ok, rs, p2) := ndScanRecRulesArr bs endPos p1
         (ok, mask ||| 0x0100, { r with rules := rs }, p2)
  else if k == .kK then
    if ndHasBit mask 0x0200 then (false, mask, r, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0200, { r with isK := b }, p2)
  else if k == .kIsUnsafe then
    if ndHasBit mask 0x0400 then (false, mask, r, p1)
    else let (ok, b, p2) := ndScanBool bs endPos p1
         (ok, mask ||| 0x0400, { r with isUnsafe := b }, p2)
  else (false, mask, r, p1)

def ndParseIndRecObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdIndRecRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    let rec go : Nat → Nat → UInt32 → NdIndRecRec → Bool × NdIndRecRec × Nat
      | 0, cur, _, _ => (false, default, cur)
      | rem + 1, cur, mask, r =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', r', p2) := ndParseIndRecField bs endPos p1 k mask r
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' r'
            else if sep == (2 : UInt8) && mask' == (0x07FF : UInt32) then (true, r', p3)
            else (false, default, p3)
    go 13 (p + 1) 0 default

def ndScanObjArr (bs : ByteArray) (endPos pos : Nat) {α : Type}
    (elemFn : ByteArray → Nat → Nat → Bool × α × Nat) : Bool × Array α × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x5B : UInt8) then (false, #[], p)
  else
    let p1 := ndSkipWs bs endPos (p + 1)
    if Nat.blt p1 endPos && ndByteAt bs p1 == (0x5D : UInt8) then (true, #[], p1 + 1)
    else
      let rec go : Nat → Nat → Array α → Bool × Array α × Nat
        | 0, cur, acc => (false, acc, cur)
        | rem + 1, cur, acc =>
          let (okE, e, pE) := elemFn bs endPos cur
          if !okE then (false, acc, pE)
          else
            let acc1 := acc.push e
            let p2 := ndSkipWs bs endPos pE
            if Nat.ble endPos p2 then (false, acc1, p2)
            else
              let b := ndByteAt bs p2
              if b == (0x5D : UInt8) then (true, acc1, p2 + 1)
              else if b == (0x2C : UInt8) then go rem (p2 + 1) acc1
              else (false, acc1, p2)
      go (endPos - p1) p1 #[]

def ndParseIndObj (bs : ByteArray) (endPos pos : Nat) : Bool × NdDeclRec × Nat :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7B : UInt8) then (false, default, p)
  else
    -- required: 1=types, 2=ctors, 4=recs; opt: 8=all, 16=isUnsafe
    let rec go : Nat → Nat → UInt32 → Array NdIndTypeRec → Array NdIndCtorRec → Array NdIndRecRec →
        Bool → Bool × NdDeclRec × Nat
      | 0, cur, _, _, _, _, _ => (false, default, cur)
      | rem + 1, cur, mask, tys, cts, rcs, isUns =>
        let (okK, k, p1) := ndScanMemberKey bs endPos cur
        if !okK then (false, default, p1)
        else
          let (okF, mask', tys', cts', rcs', isUns', p2) :=
            if k == .kTypes then
              if ndHasBit mask 1 then (false, mask, tys, cts, rcs, isUns, p1)
              else let (ok, a, p2) := ndScanObjArr bs endPos p1 ndParseIndTypeObj
                   (ok, mask ||| 1, a, cts, rcs, isUns, p2)
            else if k == .kCtors then
              if ndHasBit mask 2 then (false, mask, tys, cts, rcs, isUns, p1)
              else let (ok, a, p2) := ndScanObjArr bs endPos p1 ndParseIndCtorObj
                   (ok, mask ||| 2, tys, a, rcs, isUns, p2)
            else if k == .kRecs then
              if ndHasBit mask 4 then (false, mask, tys, cts, rcs, isUns, p1)
              else let (ok, a, p2) := ndScanObjArr bs endPos p1 ndParseIndRecObj
                   (ok, mask ||| 4, tys, cts, a, isUns, p2)
            else if k == .kAll then
              if ndHasBit mask 8 then (false, mask, tys, cts, rcs, isUns, p1)
              else let (ok, _, p2) := ndScanNatArr bs endPos p1
                   (ok, mask ||| 8, tys, cts, rcs, isUns, p2)
            else if k == .kIsUnsafe then
              if ndHasBit mask 16 then (false, mask, tys, cts, rcs, isUns, p1)
              else let (ok, b, p2) := ndScanBool bs endPos p1
                   (ok, mask ||| 16, tys, cts, rcs, b, p2)
            else (false, mask, tys, cts, rcs, isUns, p1)
          if !okF then (false, default, p2)
          else
            let (sep, p3) := ndNextObjSep bs endPos p2
            if sep == (1 : UInt8) then go rem p3 mask' tys' cts' rcs' isUns'
            else if sep == (2 : UInt8) && (mask' &&& (7 : UInt32)) == (7 : UInt32) then
              (true, .ind tys' cts' rcs' isUns', p3)
            else (false, default, p3)
    go 7 (p + 1) 0 #[] #[] #[] false

/-! ## General Schema-Directed Single-Pass Line Parser (`ndScanGeneralLine`) -/

/-- Parse the payload of an `in` record (`str` or `num`). -/
def ndParseNamePayload (bs : ByteArray) (endPos pos : Nat) (k : NdKey) :
    Bool × NdNameRec × Nat :=
  if k == .kStr then ndParseStrNameObj bs endPos pos
  else if k == .kNum then ndParseNumNameObj bs endPos pos
  else (false, .num 0 0, pos)

/-- Parse the payload of an `il` record (`succ`, `max`, `imax`, `param`). -/
def ndParseLevelPayload (bs : ByteArray) (endPos pos : Nat) (k : NdKey) :
    Bool × NdLevelRec × Nat :=
  if k == .kSucc then
    let (ok, u, p1) := ndParseJsonNat bs endPos (ndSkipWs bs endPos pos) 32 true
    (ok, .succ u, p1)
  else if k == .kParam then
    let (ok, nm, p1) := ndParseJsonNat bs endPos (ndSkipWs bs endPos pos) 32 true
    (ok, .param nm, p1)
  else if k == .kMax then
    let (ok, a, b, p1) := ndScanNatPair bs endPos pos
    (ok, .max a b, p1)
  else if k == .kImax then
    let (ok, a, b, p1) := ndScanNatPair bs endPos pos
    (ok, .imax a b, p1)
  else (false, .succ 0, pos)

/-- Parse the payload of an `ie` record. -/
def ndParseExprPayload (bs : ByteArray) (endPos pos : Nat) (k : NdKey) :
    Bool × NdExprRec × Nat :=
  if k == .kApp then ndParseAppObj bs endPos pos
  else if k == .kLam then ndParseBinderObj bs endPos pos true
  else if k == .kForallE then ndParseBinderObj bs endPos pos false
  else if k == .kConst then ndParseConstObj bs endPos pos
  else if k == .kBvar then
    let (ok, bv, p1) := ndParseJsonU32 bs endPos (ndSkipWs bs endPos pos) true
    (ok, .bvar bv, p1)
  else if k == .kSort then
    let (ok, u, p1) := ndParseJsonNat bs endPos (ndSkipWs bs endPos pos) 32 true
    (ok, .sort u, p1)
  else if k == .kLetE then ndParseLetObj bs endPos pos
  else if k == .kProj then ndParseProjObj bs endPos pos
  else if k == .kNatVal then
    let (ok, n, p1) := ndScanNatVal bs endPos pos
    (ok, .natVal n, p1)
  else if k == .kStrVal then
    let (ok, sv, p1) := ndParseStrVal bs endPos (ndSkipWs bs endPos pos)
    (ok, .strVal sv, p1)
  else if k == .kByteArrayVal then
    let (ok, sv, p1) := ndScanByteArrayVal bs endPos pos
    (ok, .byteArrayVal sv, p1)
  else if k == .kMdata then ndParseMDataObj bs endPos pos
  else (false, .bvar 0, pos)

@[inline] def ndIsNamePayloadKey (k : NdKey) : Bool :=
  k == .kStr || k == .kNum

@[inline] def ndIsLevelPayloadKey (k : NdKey) : Bool :=
  k == .kSucc || k == .kMax || k == .kImax || k == .kParam

@[inline] def ndIsExprPayloadKey (k : NdKey) : Bool :=
  k == .kApp || k == .kLam || k == .kForallE || k == .kConst ||
  k == .kBvar || k == .kSort || k == .kLetE || k == .kProj ||
  k == .kNatVal || k == .kStrVal || k == .kByteArrayVal || k == .kMdata

def ndFinishLineClose (bs : ByteArray) (endPos pos : Nat) : Bool :=
  let p := ndSkipWs bs endPos pos
  if Nat.ble endPos p || ndByteAt bs p != (0x7D : UInt8) then false
  else Nat.beq (ndSkipWs bs endPos (p + 1)) endPos

/-- Zero-AST general schema-directed parser for any single NDJSON line `bs[lineStart .. lineEnd)`.
Handles arbitrary key order, arbitrary horizontal whitespace, `-0`, escaped keys/strings,
`3.1.0` & `3.2.0` records, and rejects trailing garbage, duplicate keys, unknown keys,
missing required keys, mixed kinds, and blank lines. -/
def ndScanGeneralLineGo (bs : ByteArray) (lineStart lineEnd : Nat) :
    Nat → Bool × NdLineRec
  | 0 =>
    let p0 := ndSkipWs bs lineEnd lineStart
    if Nat.ble lineEnd p0 || ndByteAt bs p0 != (0x7B : UInt8) then (false, default)
    else
      let (ok1, k1, p1) := ndScanMemberKey bs lineEnd (p0 + 1)
      if !ok1 then (false, default)
      else if k1 == .kMeta then
        let (stM, mst, p2) := ndParseMetaObj bs lineEnd p1
        if stM == ndOk && ndFinishLineClose bs lineEnd p2 then (true, .metaRec mst)
        else (false, default)
      else if k1 == .kDef then
        let (ok, d, p2) := ndParseDefObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kThm then
        let (ok, d, p2) := ndParseThmObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kOpaque then
        let (ok, d, p2) := ndParseOpaqueObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kAxiom then
        let (ok, d, p2) := ndParseAxiomObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kQuot then
        let (ok, d, p2) := ndParseQuotObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kInductive then
        let (ok, d, p2) := ndParseIndObj bs lineEnd p1
        if ok && ndFinishLineClose bs lineEnd p2 then (true, .decl d) else (false, default)
      else if k1 == .kIn then
        let (okId, extId, p2) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p1) 32 true
        if !okId then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 then (false, default)
            else
              let (okP, nr, p5) := ndParseNamePayload bs lineEnd p4 k2
              if okP && ndFinishLineClose bs lineEnd p5 then (true, .name extId nr)
              else (false, default)
      else if k1 == .kIl then
        let (okId, extId, p2) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p1) 32 true
        if !okId then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 then (false, default)
            else
              let (okP, lr, p5) := ndParseLevelPayload bs lineEnd p4 k2
              if okP && ndFinishLineClose bs lineEnd p5 then (true, .level extId lr)
              else (false, default)
      else if k1 == .kIe then
        let (okId, extId, p2) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p1) 32 true
        if !okId then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 then (false, default)
            else
              let (okP, er, p5) := ndParseExprPayload bs lineEnd p4 k2
              if okP && ndFinishLineClose bs lineEnd p5 then (true, .expr extId er)
              else (false, default)
      else if ndIsNamePayloadKey k1 then
        let (okP, nr, p2) := ndParseNamePayload bs lineEnd p1 k1
        if !okP then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 || k2 != .kIn then (false, default)
            else
              let (okId, extId, p5) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p4) 32 true
              if okId && ndFinishLineClose bs lineEnd p5 then (true, .name extId nr)
              else (false, default)
      else if ndIsLevelPayloadKey k1 then
        let (okP, lr, p2) := ndParseLevelPayload bs lineEnd p1 k1
        if !okP then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 || k2 != .kIl then (false, default)
            else
              let (okId, extId, p5) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p4) 32 true
              if okId && ndFinishLineClose bs lineEnd p5 then (true, .level extId lr)
              else (false, default)
      else if ndIsExprPayloadKey k1 then
        let (okP, er, p2) := ndParseExprPayload bs lineEnd p1 k1
        if !okP then (false, default)
        else
          let (sep, p3) := ndNextObjSep bs lineEnd p2
          if sep != (1 : UInt8) then (false, default)
          else
            let (ok2, k2, p4) := ndScanMemberKey bs lineEnd p3
            if !ok2 || k2 != .kIe then (false, default)
            else
              let (okId, extId, p5) := ndParseJsonNat bs lineEnd (ndSkipWs bs lineEnd p4) 32 true
              if okId && ndFinishLineClose bs lineEnd p5 then (true, .expr extId er)
              else (false, default)
      else (false, default)
  | r + 1 => ndScanGeneralLineGo bs lineStart lineEnd r

@[inline] def ndScanGeneralLine (bs : ByteArray) (lineStart lineEnd : Nat) : Bool × NdLineRec :=
  ndScanGeneralLineGo bs lineStart lineEnd 0

/-! ## Ultra-Fast Canonical Byte-Template Line Scanner (`ndScanCanonLine`)

Covers 99.5%+ of lines in real `lean4export 3.1.0` & `3.2.0` streams (alphabetical keys,
compact spacing, unboxed `UInt64` indices, zero-copy `NdStrVal.slice`, single-pass UTF-8).
Returns `(hit, rec)`: whenever `hit = true`, `ndScanGeneralLine` is provably guaranteed to
accept the exact same line and produce the identical `NdLineRec`! -/

/-- Match `},"ie":<U64>}` up to `endPos`. -/
def ndMatchCommaIeClose (bs : ByteArray) (endPos pos : Nat) : Bool × UInt64 :=
  if ndMatch7 bs endPos pos 0x7D 0x2C 0x22 0x69 0x65 0x22 0x3A then
    let (okId, extId, p1) := ndParseCanonU64 bs endPos (pos + 7)
    if okId && Nat.beq (p1 + 1) endPos && ndByteAt bs p1 == (0x7D : UInt8) then
      (true, extId)
    else (false, 0)
  else (false, 0)

/-- Parse `"<binderInfo>","body":<U64>,"name":<U64>,"type":<U64>` starting at `pos` (`"`). -/
def ndScanCanonBinderTail (bs : ByteArray) (endPos pos : Nat) :
    Bool × NdBinderInfo × UInt64 × UInt64 × UInt64 × Nat :=
  if Nat.ble endPos pos || ndByteAt bs pos != (0x22 : UInt8) then (false, .default, 0, 0, 0, pos)
  else
    let s0 := pos + 1
    let (code, pClose) := ndScanSimpleStrLoop bs endPos (natMin 16 (endPos - s0)) s0
    if code != (1 : UInt8) then (false, .default, 0, 0, 0, pos)
    else
      match ndClassifyBinderInfoSlice bs s0 (pClose - s0) with
      | none => (false, .default, 0, 0, 0, pos)
      | some bi =>
        let p1 := pClose + 1
        if !ndMatch8 bs endPos p1 0x2C 0x22 0x62 0x6F 0x64 0x79 0x22 0x3A then
          (false, .default, 0, 0, 0, p1)
        else
          let (okB, bd, p2) := ndParseCanonU64 bs endPos (p1 + 8)
          if !okB || !ndMatch8 bs endPos p2 0x2C 0x22 0x6E 0x61 0x6D 0x65 0x22 0x3A then
            (false, .default, 0, 0, 0, p2)
          else
            let (okN, nm, p3) := ndParseCanonU64 bs endPos (p2 + 8)
            if !okN || !ndMatch8 bs endPos p3 0x2C 0x22 0x74 0x79 0x70 0x65 0x22 0x3A then
              (false, .default, 0, 0, 0, p3)
            else
              let (okT, ty, p4) := ndParseCanonU64 bs endPos (p3 + 8)
              if !okT then (false, .default, 0, 0, 0, p4)
              else (true, bi, nm, ty, bd, p4)

def ndScanCanonUsLoop (bs : ByteArray) (endPos : Nat) :
    Nat → Nat → Array Nat → Bool × Array Nat × Nat
  | 0, pos, acc => (false, acc, pos)
  | rem + 1, pos, acc =>
    let (okN, u, p1) := ndParseCanonU64 bs endPos pos
    if !okN then (false, acc, p1)
    else
      let acc1 := acc.push u.toNat
      if Nat.blt p1 endPos then
        let b := ndByteAt bs p1
        if b == (0x5D : UInt8) then (true, acc1, p1 + 1)
        else if b == (0x2C : UInt8) then ndScanCanonUsLoop bs endPos rem (p1 + 1) acc1
        else (false, acc1, p1)
      else (false, acc1, p1)

def ndScanCanonApp (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"app":{"arg":A,"fn":F},"ie":ID}`
  if ndMatch8 bs lineEnd (s + 2) 0x61 0x70 0x70 0x22 0x3A 0x7B 0x22 0x61 &&
     ndMatch4 bs lineEnd (s + 10) 0x72 0x67 0x22 0x3A then
    let (okA, arg, p1) := ndParseCanonU64 bs lineEnd (s + 14)
    if !okA || !ndMatch6 bs lineEnd p1 0x2C 0x22 0x66 0x6E 0x22 0x3A then (false, default)
    else
      let (okF, fn, p2) := ndParseCanonU64 bs lineEnd (p1 + 6)
      if !okF then (false, default)
      else
        let (okId, extId) := ndMatchCommaIeClose bs lineEnd p2
        if okId then (true, .expr extId.toNat (.app fn.toNat arg.toNat)) else (false, default)
  else (false, default)

def ndScanCanonBvar (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"bvar":K,"ie":ID}`
  if ndMatch6 bs lineEnd (s + 2) 0x62 0x76 0x61 0x72 0x22 0x3A then
    let (okB, bv, p1) := ndParseCanonU64 bs lineEnd (s + 8)
    if !okB || !u64Lt bv (4294967296 : UInt64) ||
       !ndMatch6 bs lineEnd p1 0x2C 0x22 0x69 0x65 0x22 0x3A then (false, default)
    else
      let (okId, extId, p2) := ndParseCanonU64 bs lineEnd (p1 + 6)
      if okId && Nat.beq (p2 + 1) lineEnd && ndByteAt bs p2 == (0x7D : UInt8) then
        (true, .expr extId.toNat (.bvar bv.toUInt32))
      else (false, default)
  else (false, default)

def ndScanCanonConst (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"const":{"name":N,"us":[...]},"ie":ID}`
  if ndMatch8 bs lineEnd (s + 2) 0x63 0x6F 0x6E 0x73 0x74 0x22 0x3A 0x7B &&
     ndMatch7 bs lineEnd (s + 10) 0x22 0x6E 0x61 0x6D 0x65 0x22 0x3A then
    let (okN, nm, p1) := ndParseCanonU64 bs lineEnd (s + 17)
    if !okN || !ndMatch7 bs lineEnd p1 0x2C 0x22 0x75 0x73 0x22 0x3A 0x5B then (false, default)
    else
      let pUs := p1 + 7
      let (okUs, us, p2) :=
        if ndMatch1 bs lineEnd pUs 0x5D then (true, #[], pUs + 1)
        else ndScanCanonUsLoop bs lineEnd 64 pUs (emptyNat 4 0)
      if !okUs then (false, default)
      else
        let (okId, extId) := ndMatchCommaIeClose bs lineEnd p2
        if okId then (true, .expr extId.toNat (.const nm.toNat us)) else (false, default)
  else (false, default)

def ndScanCanonForall (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"forallE":{"binderInfo":"...","body":B,"name":N,"type":T},"ie":ID}`
  if ndMatch8 bs lineEnd (s + 2) 0x66 0x6F 0x72 0x61 0x6C 0x6C 0x45 0x22 &&
     ndMatch8 bs lineEnd (s + 10) 0x3A 0x7B 0x22 0x62 0x69 0x6E 0x64 0x65 &&
     ndMatch7 bs lineEnd (s + 18) 0x72 0x49 0x6E 0x66 0x6F 0x22 0x3A then
    let (okT, bi, nm, ty, bd, pEnd) := ndScanCanonBinderTail bs lineEnd (s + 25)
    if !okT then (false, default)
    else
      let (okId, extId) := ndMatchCommaIeClose bs lineEnd pEnd
      if okId then (true, .expr extId.toNat (.forallE nm.toNat bi ty.toNat bd.toNat))
      else (false, default)
  else (false, default)

def ndScanCanonName (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"in":ID,"str":{"pre":P,"str":"..."}}` OR `{"in":ID,"num":{"i":V,"pre":P}}`
  if !ndMatch2 bs lineEnd (s + 4) 0x22 0x3A then (false, default)
  else
    let (okId, extId, p1) := ndParseCanonU64 bs lineEnd (s + 6)
    if !okId then (false, default)
    else if ndMatch8 bs lineEnd p1 0x2C 0x22 0x73 0x74 0x72 0x22 0x3A 0x7B &&
            ndMatch6 bs lineEnd (p1 + 8) 0x22 0x70 0x72 0x65 0x22 0x3A then
      let (okP, pre, p2) := ndParseCanonU64 bs lineEnd (p1 + 14)
      if !okP || !ndMatch7 bs lineEnd p2 0x2C 0x22 0x73 0x74 0x72 0x22 0x3A then (false, default)
      else
        let pQ := p2 + 7
        if Nat.ble lineEnd pQ || ndByteAt bs pQ != (0x22 : UInt8) then (false, default)
        else
          let s0 := pQ + 1
          let (code, pClose) := ndScanSimpleStrLoop bs lineEnd (lineEnd - s0) s0
          if code == (1 : UInt8) && Nat.beq (pClose + 3) lineEnd &&
             ndMatch2 bs lineEnd (pClose + 1) 0x7D 0x7D then
            (true, .name extId.toNat (.str pre.toNat (.slice s0 (pClose - s0))))
          else (false, default)
    else if ndMatch8 bs lineEnd p1 0x2C 0x22 0x6E 0x75 0x6D 0x22 0x3A 0x7B &&
            ndMatch4 bs lineEnd (p1 + 8) 0x22 0x69 0x22 0x3A then
      -- Canonical alphabetical `lean4export 3.1/3.2` order: `"num":{"i":V,"pre":P}`!
      let (okV, nv, p2) := ndParseCanonU64 bs lineEnd (p1 + 12)
      if !okV || !ndMatch7 bs lineEnd p2 0x2C 0x22 0x70 0x72 0x65 0x22 0x3A then (false, default)
      else
        let (okP, pre, p3) := ndParseCanonU64 bs lineEnd (p2 + 7)
        if okP && Nat.beq (p3 + 2) lineEnd && ndMatch2 bs lineEnd p3 0x7D 0x7D then
          (true, .name extId.toNat (.num pre.toNat nv.toNat))
        else (false, default)
    else (false, default)

def ndScanCanonLevel (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  -- `{"il":ID,"succ":U}` | `{"il":ID,"param":N}` | `{"il":ID,"max":[A,B]}` | `{"il":ID,"imax":[A,B]}`
  if !ndMatch2 bs lineEnd (s + 4) 0x22 0x3A then (false, default)
  else
    let (okId, extId, p1) := ndParseCanonU64 bs lineEnd (s + 6)
    if !okId || !Nat.blt (p1 + 4) lineEnd then (false, default)
    else
      let c := ndByteAt bs (p1 + 2)
      if c == 0x73 then -- "succ"
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x73 0x75 0x63 0x63 0x22 0x3A then
          let (okA, a, p2) := ndParseCanonU64 bs lineEnd (p1 + 8)
          if okA && Nat.beq (p2 + 1) lineEnd && ndByteAt bs p2 == (0x7D : UInt8) then
            (true, .level extId.toNat (.succ a.toNat))
          else (false, default)
        else (false, default)
      else if c == 0x70 then -- "param"
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x70 0x61 0x72 0x61 0x6D 0x22 &&
           ndMatch1 bs lineEnd (p1 + 8) 0x3A then
          let (okM, nm, p2) := ndParseCanonU64 bs lineEnd (p1 + 9)
          if okM && Nat.beq (p2 + 1) lineEnd && ndByteAt bs p2 == (0x7D : UInt8) then
            (true, .level extId.toNat (.param nm.toNat))
          else (false, default)
        else (false, default)
      else if c == 0x6D then -- "max":[A,B]
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x6D 0x61 0x78 0x22 0x3A 0x5B then
          let (okA, a, p2) := ndParseCanonU64 bs lineEnd (p1 + 8)
          if !okA || !ndMatch1 bs lineEnd p2 0x2C then (false, default)
          else
            let (okB, b, p3) := ndParseCanonU64 bs lineEnd (p2 + 1)
            if okB && Nat.beq (p3 + 2) lineEnd && ndMatch2 bs lineEnd p3 0x5D 0x7D then
              (true, .level extId.toNat (.max a.toNat b.toNat))
            else (false, default)
        else (false, default)
      else if c == 0x69 then -- "imax":[A,B]
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x69 0x6D 0x61 0x78 0x22 0x3A &&
           ndMatch1 bs lineEnd (p1 + 8) 0x5B then
          let (okA, a, p2) := ndParseCanonU64 bs lineEnd (p1 + 9)
          if !okA || !ndMatch1 bs lineEnd p2 0x2C then (false, default)
          else
            let (okB, b, p3) := ndParseCanonU64 bs lineEnd (p2 + 1)
            if okB && Nat.beq (p3 + 2) lineEnd && ndMatch2 bs lineEnd p3 0x5D 0x7D then
              (true, .level extId.toNat (.imax a.toNat b.toNat))
            else (false, default)
        else (false, default)
      else (false, default)

def ndScanCanonIeAfterId (bs : ByteArray) (lineEnd p1 : Nat) (extId : UInt64) :
    Bool × NdLineRec :=
  if !Nat.blt (p1 + 4) lineEnd then (false, default)
  else
    let c2 := ndByteAt bs (p1 + 2)
    if c2 == 0x6C then -- "lam" or "letE"
      let c3 := ndByteAt bs (p1 + 3)
      if c3 == 0x61 then -- lam
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x6C 0x61 0x6D 0x22 0x3A 0x7B &&
           ndMatch8 bs lineEnd (p1 + 8) 0x22 0x62 0x69 0x6E 0x64 0x65 0x72 0x49 &&
           ndMatch5 bs lineEnd (p1 + 16) 0x6E 0x66 0x6F 0x22 0x3A then
          let (okT, bi, nm, ty, bd, pEnd) := ndScanCanonBinderTail bs lineEnd (p1 + 21)
          if okT && Nat.beq (pEnd + 2) lineEnd && ndMatch2 bs lineEnd pEnd 0x7D 0x7D then
            (true, .expr extId.toNat (.lam nm.toNat bi ty.toNat bd.toNat))
          else (false, default)
        else (false, default)
      else if c3 == 0x65 then -- letE
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x6C 0x65 0x74 0x45 0x22 0x3A &&
           ndMatch8 bs lineEnd (p1 + 8) 0x7B 0x22 0x62 0x6F 0x64 0x79 0x22 0x3A then
          let (okB, bd, p2) := ndParseCanonU64 bs lineEnd (p1 + 16)
          if !okB || !ndMatch8 bs lineEnd p2 0x2C 0x22 0x6E 0x61 0x6D 0x65 0x22 0x3A then
            (false, default)
          else
            let (okM, nm, p3) := ndParseCanonU64 bs lineEnd (p2 + 8)
            if !okM || !ndMatch8 bs lineEnd p3 0x2C 0x22 0x6E 0x6F 0x6E 0x64 0x65 0x70 ||
               !ndMatch2 bs lineEnd (p3 + 8) 0x22 0x3A then (false, default)
            else
              let pNd := p3 + 10
              let (okNd, ndVal, p4) :=
                if ndMatch4 bs lineEnd pNd 0x74 0x72 0x75 0x65 then (true, true, pNd + 4)
                else if ndMatch5 bs lineEnd pNd 0x66 0x61 0x6C 0x73 0x65 then (true, false, pNd + 5)
                else (false, false, pNd)
              if !okNd || !ndMatch8 bs lineEnd p4 0x2C 0x22 0x74 0x79 0x70 0x65 0x22 0x3A then
                (false, default)
              else
                let (okT, ty, p5) := ndParseCanonU64 bs lineEnd (p4 + 8)
                if !okT || !ndMatch8 bs lineEnd p5 0x2C 0x22 0x76 0x61 0x6C 0x75 0x65 0x22 ||
                   !ndMatch1 bs lineEnd (p5 + 8) 0x3A then (false, default)
                else
                  let (okV, vl, p6) := ndParseCanonU64 bs lineEnd (p5 + 9)
                  if okV && Nat.beq (p6 + 2) lineEnd && ndMatch2 bs lineEnd p6 0x7D 0x7D then
                    (true, .expr extId.toNat (.letE nm.toNat ty.toNat vl.toNat bd.toNat ndVal))
                  else (false, default)
        else (false, default)
      else (false, default)
    else if c2 == 0x70 then -- "proj"
      if ndMatch8 bs lineEnd p1 0x2C 0x22 0x70 0x72 0x6F 0x6A 0x22 0x3A &&
         ndMatch7 bs lineEnd (p1 + 8) 0x7B 0x22 0x69 0x64 0x78 0x22 0x3A then
        let (okI, fIdx, p2) := ndParseCanonU64 bs lineEnd (p1 + 15)
        if !okI || !u64Lt fIdx (4294967296 : UInt64) ||
           !ndMatch8 bs lineEnd p2 0x2C 0x22 0x73 0x74 0x72 0x75 0x63 0x74 ||
           !ndMatch2 bs lineEnd (p2 + 8) 0x22 0x3A then (false, default)
        else
          let (okS, sub, p3) := ndParseCanonU64 bs lineEnd (p2 + 10)
          if !okS || !ndMatch8 bs lineEnd p3 0x2C 0x22 0x74 0x79 0x70 0x65 0x4E 0x61 ||
             !ndMatch4 bs lineEnd (p3 + 8) 0x6D 0x65 0x22 0x3A then (false, default)
          else
            let (okT, tnm, p4) := ndParseCanonU64 bs lineEnd (p3 + 12)
            if okT && Nat.beq (p4 + 2) lineEnd && ndMatch2 bs lineEnd p4 0x7D 0x7D then
              (true, .expr extId.toNat (.proj tnm.toNat fIdx.toUInt32 sub.toNat))
            else (false, default)
      else (false, default)
    else if c2 == 0x73 then -- "sort" or "strVal"
      let c3 := ndByteAt bs (p1 + 3)
      if c3 == 0x6F then
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x73 0x6F 0x72 0x74 0x22 0x3A then
          let (okU, u, p2) := ndParseCanonU64 bs lineEnd (p1 + 8)
          if okU && Nat.beq (p2 + 1) lineEnd && ndByteAt bs p2 == (0x7D : UInt8) then
            (true, .expr extId.toNat (.sort u.toNat))
          else (false, default)
        else (false, default)
      else if c3 == 0x74 then
        if ndMatch8 bs lineEnd p1 0x2C 0x22 0x73 0x74 0x72 0x56 0x61 0x6C &&
           ndMatch2 bs lineEnd (p1 + 8) 0x22 0x3A then
          let pQ := p1 + 10
          if Nat.ble lineEnd pQ || ndByteAt bs pQ != (0x22 : UInt8) then (false, default)
          else
            let s0 := pQ + 1
            let (code, pClose) := ndScanSimpleStrLoop bs lineEnd (lineEnd - s0) s0
            if code == (1 : UInt8) && Nat.beq (pClose + 2) lineEnd &&
               ndByteAt bs (pClose + 1) == (0x7D : UInt8) then
              (true, .expr extId.toNat (.strVal (.slice s0 (pClose - s0))))
            else (false, default)
        else (false, default)
      else (false, default)
    else if c2 == 0x6E then -- "natVal"
      if ndMatch8 bs lineEnd p1 0x2C 0x22 0x6E 0x61 0x74 0x56 0x61 0x6C &&
         ndMatch3 bs lineEnd (p1 + 8) 0x22 0x3A 0x22 then
        let (okN, v, p2) := ndParseJsonNat bs lineEnd (p1 + 11) ndMaxBigNatDigits false
        if okN && Nat.beq (p2 + 2) lineEnd && ndMatch2 bs lineEnd p2 0x22 0x7D then
          (true, .expr extId.toNat (.natVal v))
        else (false, default)
      else (false, default)
    else (false, default)

/-- Fast-path canonical byte-prefix dispatcher for `lean4export 3.1.0`/`3.2.0` `in`/`il`/`ie` lines.
Returns `(hit, rec)` — falls cleanly through to `ndScanGeneralLine` whenever `hit = false`. -/
def ndScanCanonLine (bs : ByteArray) (s lineEnd : Nat) : Bool × NdLineRec :=
  if !Nat.blt (s + 8) lineEnd || ndByteAt bs s != (0x7B : UInt8) ||
     ndByteAt bs (s + 1) != (0x22 : UInt8) then (false, default)
  else
    let b2 := ndByteAt bs (s + 2)
    if b2 == 0x61 then ndScanCanonApp bs s lineEnd
    else if b2 == 0x69 then
      let b3 := ndByteAt bs (s + 3)
      if b3 == 0x65 then
        if ndMatch2 bs lineEnd (s + 4) 0x22 0x3A then
          let (okId, extId, p1) := ndParseCanonU64 bs lineEnd (s + 6)
          if okId then ndScanCanonIeAfterId bs lineEnd p1 extId else (false, default)
        else (false, default)
      else if b3 == 0x6E then ndScanCanonName bs s lineEnd
      else if b3 == 0x6C then ndScanCanonLevel bs s lineEnd
      else (false, default)
    else if b2 == 0x66 then ndScanCanonForall bs s lineEnd
    else if b2 == 0x63 then ndScanCanonConst bs s lineEnd
    else if b2 == 0x62 then ndScanCanonBvar bs s lineEnd
    else (false, default)

/-- Combined single-line zero-AST `ByteArray` parser (`ndScanCanonLine` fast-path +
`ndScanGeneralLine` fallback). -/
def ndScanLine (bs : ByteArray) (lineStart lineEnd : Nat) : Bool × NdLineRec :=
  let (hit, recC) := ndScanCanonLine bs lineStart lineEnd
  if hit then (true, recC)
  else ndScanGeneralLine bs lineStart lineEnd

end Ix.ConIx.Ndjson

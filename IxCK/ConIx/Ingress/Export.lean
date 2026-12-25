module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Order
public import IxCK.ConIx.Ingress.IxeV6

@[expose] public section

/-!
# Fast Verified `lean4export` `3.1.0`/`3.2.0` NDJSON Reader (`IxCK.ConIx.Ingress.Export`)

Track 2 Ingress Path 2A of `ConIx-KHM` (`con-ix-06-design.md` §3.1):
* **Dual-layer line parser (zero `String`, zero `Std.HashMap`, zero `USize`):**
  1. **Canonical fast-path byte-template matcher** directly over raw UTF-8 line slices
     (`{"in":…}`, `{"il":…}`, `{"ie":…}`, `{"def":…}`, `{"thm":…}`) with zero AST allocation.
  2. **Total verified recursive-descent JSON fallback (`JVal` + `parseJsonTotal`)** handling
     arbitrary whitespace, reordered object keys, escaped strings (`\"`, `\\`, `\n`, `\t`,
     `\uXXXX`), `meta`, `mdata`, `axiom`, `opaque`, `quot`, and `inductive` blocks.
* **`diesis`-style direct export-ID bulk loading + compact `12 B/node` lazy `ProofExportTable`:**
  - `ExportNameTable` (`0 = anonymous`), `ExportLevelTable` (`0 = zero`), and
    `ProofExportTable` (`tag : Array UInt32`, `op0 : Array UInt32`, `op1 : Array UInt32`)
    index export IDs directly in `O(1)` with zero Phase-A hash-cons churn.
  - `.thm` (and `.opaq`) proof bodies stay out of `EnvExprSoA`: Phase A materializes ONLY
    nodes reachable from `type` into `EnvExprSoA`, enforces `valOrOff = 0`, and records
    `valExportId` in `TaskPermSoA.proofByteOff` for lazy Phase-B decoding directly into
    per-worker `ScratchExprSoA` (`decodeExportTaskProofToScratch`).
* **Exact Lean Kernel Arena Exit Codes (`0` ACCEPT, `1` REJECT, `2` DECLINE):**
  - Enforces `meta` first & once, `exporter.name == "lean4export"`,
    `format.version ∈ {"3.1.0", "3.2.0"}` (else `DECLINE = 2`).
  - Declines (`2`) on `unsafe`/`partial` definitions, `isUnsafe` declarations, non-standard
    axioms (unless `allowAxioms = true`), `BigNat > 128 MiB`, or table caps.
  - Tolerates `sorryAx` declaration without installing it (any use fails closed!).
  - Anti-spoofing (`F-016`): name `"Nat"` NEVER enables `capBitNat` unless structurally certified!
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role)

local instance (priority := high) instBEqU8Export : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Export : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Export : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatExport : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolExport : BEq Bool := ⟨beqBool⟩

/-! ## Exact Lean Kernel Arena Verdict Codes -/

def arenaAccept  : UInt32 := 0
def arenaReject  : UInt32 := 1
def arenaDecline : UInt32 := 2

/-! ## Raw ASCII Byte Helpers (Zero `String` Literals) -/

@[inline] def isWsByte (b : UInt8) : Bool :=
  b == (0x20 : UInt8) || b == (0x09 : UInt8) || b == (0x0D : UInt8) || b == (0x0A : UInt8)

@[inline] def isDigitByte (b : UInt8) : Bool :=
  Nat.ble 0x30 b.toNat && Nat.ble b.toNat 0x39

def skipWsLoop (bs : Array UInt8) (endPos : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then pos
    else if isWsByte (bs.getD pos (0 : UInt8)) then skipWsLoop bs endPos rem (pos + 1)
    else pos

@[inline] def skipWs (bs : Array UInt8) (endPos pos : Nat) : Nat :=
  skipWsLoop bs endPos (endPos - pos) pos

def matchBytesLoop (bs pat : Array UInt8) (endPos off : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble pat.size i then true
    else if !Nat.blt (off + i) endPos then false
    else if bs.getD (off + i) (0 : UInt8) != pat.getD i (0 : UInt8) then false
    else matchBytesLoop bs pat endPos off rem (i + 1)

@[inline] def matchBytesAt (bs pat : Array UInt8) (endPos off : Nat) : Bool :=
  Nat.ble (off + pat.size) endPos && matchBytesLoop bs pat endPos off pat.size 0

@[inline] def eqSliceBytes (bs : Array UInt8) (off len : Nat) (pat : Array UInt8) : Bool :=
  Nat.beq len pat.size && matchBytesLoop bs pat (off + len) off pat.size 0

@[inline] def eqBytesArr (a b : Array UInt8) : Bool :=
  Nat.beq a.size b.size && matchBytesLoop a b a.size 0 b.size 0

/-- Parse an unsigned decimal `Nat` (`≤ maxDigits`) directly from `bs[pos .. endPos)`.
Rejects leading zeros (except `"0"` itself) for canonical JSON numerals. -/
def parseDecNatLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, pos, acc, cnt => (Nat.blt 0 cnt, acc, pos)
  | rem + 1, pos, acc, cnt =>
    if Nat.ble endPos pos then (Nat.blt 0 cnt, acc, pos)
    else
      let b := bs.getD pos (0 : UInt8)
      if isDigitByte b then
        parseDecNatLoop bs endPos rem (pos + 1) (acc * 10 + (b.toNat - 0x30)) (cnt + 1)
      else (Nat.blt 0 cnt, acc, pos)

def parseJsonNat (bs : Array UInt8) (endPos pos : Nat) (maxDigits : Nat := 32) :
    Bool × Nat × Nat :=
  if Nat.ble endPos pos then (false, 0, pos)
  else
    let b0 := bs.getD pos (0 : UInt8)
    if !isDigitByte b0 then (false, 0, pos)
    else if b0 == (0x30 : UInt8) then
      if Nat.blt (pos + 1) endPos && isDigitByte (bs.getD (pos + 1) (0 : UInt8)) then
        (false, 0, pos)  -- reject non-canonical leading zero!
      else (true, 0, pos + 1)
    else
      parseDecNatLoop bs endPos (natMin maxDigits (endPos - pos)) pos 0 0

/-- Parse a canonical decimal `Nat` inside quotes (`"natVal":"12345"`), supporting
arbitrary-precision `BigNat` up to `38,654,705` decimal digits (`~128 MiB`). -/
def parseQuotedBigNat (bs : Array UInt8) (endPos pos : Nat) : Bool × Nat × Nat :=
  if Nat.ble endPos pos || bs.getD pos (0 : UInt8) != (0x22 : UInt8) then (false, 0, pos)
  else
    let p0 := pos + 1
    let (okN, val, p1) := parseJsonNat bs endPos p0 38654705
    if !okN || Nat.ble endPos p1 || bs.getD p1 (0 : UInt8) != (0x22 : UInt8) then
      (false, 0, p1)
    else (true, val, p1 + 1)

/-- Fast unescaped JSON string scan: returns `(ok, startOff, byteLen, nextPos)` if
`bs[pos..)` is `"..."` with NO backslash escapes or control chars `< 0x20`. -/
def scanSimpleJsonStrLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Bool × Nat
  | 0, pos => (false, pos)
  | rem + 1, pos =>
    if Nat.ble endPos pos then (false, pos)
    else
      let b := bs.getD pos (0 : UInt8)
      if b == (0x22 : UInt8) then (true, pos)
      else if b == (0x5C : UInt8) || Nat.blt b.toNat 0x20 then (false, pos)
      else scanSimpleJsonStrLoop bs endPos rem (pos + 1)

def parseSimpleJsonStr (bs : Array UInt8) (endPos pos : Nat) : Bool × Nat × Nat × Nat :=
  if Nat.ble endPos pos || bs.getD pos (0 : UInt8) != (0x22 : UInt8) then (false, 0, 0, pos)
  else
    let s0 := pos + 1
    let (ok, s1) := scanSimpleJsonStrLoop bs endPos (endPos - s0) s0
    if !ok then (false, 0, 0, s1) else (true, s0, s1 - s0, s1 + 1)

/-! ## Total Verified Recursive-Descent JSON Fallback Parser (`JVal`) -/

inductive JVal where
  | jNull
  | jBool (b : Bool)
  | jNat (n : Nat)
  | jStr (bytes : Array UInt8)
  | jArr (elems : Array JVal)
  | jObj (fields : Array (Array UInt8 × JVal))
  deriving Inhabited

def hexNibble (b : UInt8) : UInt32 :=
  let n := b.toNat
  if Nat.ble 0x30 n && Nat.ble n 0x39 then UInt32.ofNat (n - 0x30)
  else if Nat.ble 0x41 n && Nat.ble n 0x46 then UInt32.ofNat (n - 0x41 + 10)
  else if Nat.ble 0x61 n && Nat.ble n 0x66 then UInt32.ofNat (n - 0x61 + 10)
  else notFound32

def pushUtf8Codepoint (acc : Array UInt8) (cp : Nat) : Array UInt8 :=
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

def parseJsonStrFullLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Array UInt8 → Bool × Array UInt8 × Nat
  | 0, pos, acc => (false, acc, pos)
  | rem + 1, pos, acc =>
    if Nat.ble endPos pos then (false, acc, pos)
    else
      let b := bs.getD pos (0 : UInt8)
      if b == (0x22 : UInt8) then (true, acc, pos + 1)
      else if Nat.blt b.toNat 0x20 then (false, acc, pos)
      else if b != (0x5C : UInt8) then
        parseJsonStrFullLoop bs endPos rem (pos + 1) (acc.push b)
      else
        if Nat.ble endPos (pos + 1) then (false, acc, pos)
        else
          let e := bs.getD (pos + 1) (0 : UInt8)
          if e == (0x22 : UInt8) || e == (0x5C : UInt8) || e == (0x2F : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push e)
          else if e == (0x62 : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push (0x08 : UInt8))
          else if e == (0x66 : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push (0x0C : UInt8))
          else if e == (0x6E : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push (0x0A : UInt8))
          else if e == (0x72 : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push (0x0D : UInt8))
          else if e == (0x74 : UInt8) then
            parseJsonStrFullLoop bs endPos rem (pos + 2) (acc.push (0x09 : UInt8))
          else if e == (0x75 : UInt8) then
            if !Nat.ble (pos + 6) endPos then (false, acc, pos)
            else
              let h0 := hexNibble (bs.getD (pos + 2) 0)
              let h1 := hexNibble (bs.getD (pos + 3) 0)
              let h2 := hexNibble (bs.getD (pos + 4) 0)
              let h3 := hexNibble (bs.getD (pos + 5) 0)
              if h0 == notFound32 || h1 == notFound32 || h2 == notFound32 || h3 == notFound32 then
                (false, acc, pos)
              else
                let cp := (h0.toNat <<< 12) + (h1.toNat <<< 8) + (h2.toNat <<< 4) + h3.toNat
                -- Reject unpaired UTF-16 surrogates (`0xD800..0xDFFF`)
                if Nat.ble 0xD800 cp && Nat.ble cp 0xDFFF then (false, acc, pos)
                else parseJsonStrFullLoop bs endPos rem (pos + 6) (pushUtf8Codepoint acc cp)
          else (false, acc, pos)

def parseJsonStrFull (bs : Array UInt8) (endPos pos : Nat) : Bool × Array UInt8 × Nat :=
  if Nat.ble endPos pos || bs.getD pos (0 : UInt8) != (0x22 : UInt8) then
    (false, emptyU8 0, pos)
  else
    let (okSimple, s0, slen, p1) := parseSimpleJsonStr bs endPos pos
    if okSimple then (true, bsSliceU8 bs s0 slen, p1)
    else parseJsonStrFullLoop bs endPos (endPos - pos) (pos + 1) (emptyU8 16)

mutual

def parseJsonVal (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Bool × JVal × Nat
  | 0, pos => (false, .jNull, pos)
  | fuel + 1, pos =>
    let p := skipWs bs endPos pos
    if Nat.ble endPos p then (false, .jNull, p)
    else
      let b := bs.getD p (0 : UInt8)
      if b == (0x7B : UInt8) then
        -- `{` object
        let p1 := skipWs bs endPos (p + 1)
        if Nat.blt p1 endPos && bs.getD p1 (0 : UInt8) == (0x7D : UInt8) then
          (true, .jObj #[], p1 + 1)
        else
          parseJsonObjLoop bs endPos fuel p1 #[]
      else if b == (0x5B : UInt8) then
        -- `[` array
        let p1 := skipWs bs endPos (p + 1)
        if Nat.blt p1 endPos && bs.getD p1 (0 : UInt8) == (0x5D : UInt8) then
          (true, .jArr #[], p1 + 1)
        else
          parseJsonArrLoop bs endPos fuel p1 #[]
      else if b == (0x22 : UInt8) then
        let (ok, arr, p1) := parseJsonStrFull bs endPos p
        (ok, .jStr arr, p1)
      else if b == (0x74 : UInt8) then
        -- `true`
        if matchBytesAt bs #[0x74, 0x72, 0x75, 0x65] endPos p then (true, .jBool true, p + 4)
        else (false, .jNull, p)
      else if b == (0x66 : UInt8) then
        -- `false`
        if matchBytesAt bs #[0x66, 0x61, 0x6C, 0x73, 0x65] endPos p then (true, .jBool false, p + 5)
        else (false, .jNull, p)
      else if b == (0x6E : UInt8) then
        -- `null`
        if matchBytesAt bs #[0x6E, 0x75, 0x6C, 0x6C] endPos p then (true, .jNull, p + 4)
        else (false, .jNull, p)
      else if isDigitByte b then
        let (ok, n, p1) := parseJsonNat bs endPos p 32
        (ok, .jNat n, p1)
      else (false, .jNull, p)
termination_by structural fuel => fuel

def parseJsonArrLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Array JVal → Bool × JVal × Nat
  | 0, pos, _ => (false, .jNull, pos)
  | fuel + 1, pos, acc =>
    let (okV, v, p1) := parseJsonVal bs endPos fuel pos
    if !okV then (false, .jNull, p1)
    else
      let p2 := skipWs bs endPos p1
      if Nat.ble endPos p2 then (false, .jNull, p2)
      else
        let b := bs.getD p2 (0 : UInt8)
        if b == (0x5D : UInt8) then (true, .jArr (acc.push v), p2 + 1)
        else if b == (0x2C : UInt8) then parseJsonArrLoop bs endPos fuel (p2 + 1) (acc.push v)
        else (false, .jNull, p2)
termination_by structural fuel => fuel

def parseJsonObjLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Array (Array UInt8 × JVal) → Bool × JVal × Nat
  | 0, pos, _ => (false, .jNull, pos)
  | fuel + 1, pos, acc =>
    let p := skipWs bs endPos pos
    let (okK, k, p1) := parseJsonStrFull bs endPos p
    if !okK then (false, .jNull, p1)
    else
      let p2 := skipWs bs endPos p1
      if Nat.ble endPos p2 || bs.getD p2 (0 : UInt8) != (0x3A : UInt8) then (false, .jNull, p2)
      else
        let (okV, v, p3) := parseJsonVal bs endPos fuel (p2 + 1)
        if !okV then (false, .jNull, p3)
        else
          let p4 := skipWs bs endPos p3
          if Nat.ble endPos p4 then (false, .jNull, p4)
          else
            let b := bs.getD p4 (0 : UInt8)
            let acc1 := acc.push (k, v)
            if b == (0x7D : UInt8) then (true, .jObj acc1, p4 + 1)
            else if b == (0x2C : UInt8) then parseJsonObjLoop bs endPos fuel (p4 + 1) acc1
            else (false, .jNull, p4)
termination_by structural fuel => fuel

end

def parseJsonLineExact (bs : Array UInt8) (lineStart lineEnd : Nat) : Bool × JVal :=
  let fuel := natMin 200000 ((lineEnd - lineStart) * 2 + 16)
  let (ok, v, p1) := parseJsonVal bs lineEnd fuel lineStart
  if !ok then (false, .jNull)
  else
    let p2 := skipWs bs lineEnd p1
    (Nat.beq p2 lineEnd, v)

def jObjGetLoop (fields : Array (Array UInt8 × JVal)) (key : Array UInt8) :
    Nat → Nat → Option JVal
  | 0, _ => none
  | rem + 1, i =>
    if Nat.ble fields.size i then none
    else
      let (k, v) := fields.getD i (emptyU8 0, .jNull)
      if eqBytesArr k key then some v else jObjGetLoop fields key rem (i + 1)

@[inline] def jObjGet? (fields : Array (Array UInt8 × JVal)) (key : Array UInt8) : Option JVal :=
  jObjGetLoop fields key fields.size 0

/-! ## Compact ASCII Byte Constants (Zero `String` Literals) -/

def kMeta     : Array UInt8 := #[0x6D, 0x65, 0x74, 0x61]                                     -- "meta"
def kExporter : Array UInt8 := #[0x65, 0x78, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x72]             -- "exporter"
def kFormat   : Array UInt8 := #[0x66, 0x6F, 0x72, 0x6D, 0x61, 0x74]                         -- "format"
def kLean     : Array UInt8 := #[0x6C, 0x65, 0x61, 0x6E]                                     -- "lean"
def kName     : Array UInt8 := #[0x6E, 0x61, 0x6D, 0x65]                                     -- "name"
def kVersion  : Array UInt8 := #[0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]                   -- "version"
def kLean4Exp : Array UInt8 := #[0x6C, 0x65, 0x61, 0x6E, 0x34, 0x65, 0x78, 0x70, 0x6F, 0x72, 0x74] -- "lean4export"
def kVer310   : Array UInt8 := #[0x33, 0x2E, 0x31, 0x2E, 0x30]                               -- "3.1.0"
def kVer320   : Array UInt8 := #[0x33, 0x2E, 0x32, 0x2E, 0x30]                               -- "3.2.0"
def kIn       : Array UInt8 := #[0x69, 0x6E]                                                 -- "in"
def kIl       : Array UInt8 := #[0x69, 0x6C]                                                 -- "il"
def kIe       : Array UInt8 := #[0x69, 0x65]                                                 -- "ie"
def kStr      : Array UInt8 := #[0x73, 0x74, 0x72]                                           -- "str"
def kNum      : Array UInt8 := #[0x6E, 0x75, 0x6D]                                           -- "num"
def kPre      : Array UInt8 := #[0x70, 0x72, 0x65]                                           -- "pre"
def kI        : Array UInt8 := #[0x69]                                                       -- "i"
def kSucc     : Array UInt8 := #[0x73, 0x75, 0x63, 0x63]                                     -- "succ"
def kMax      : Array UInt8 := #[0x6D, 0x61, 0x78]                                           -- "max"
def kIMax     : Array UInt8 := #[0x69, 0x6D, 0x61, 0x78]                                     -- "imax"
def kParam    : Array UInt8 := #[0x70, 0x61, 0x72, 0x61, 0x6D]                               -- "param"
def kBVar     : Array UInt8 := #[0x62, 0x76, 0x61, 0x72]                                     -- "bvar"
def kSort     : Array UInt8 := #[0x73, 0x6F, 0x72, 0x74]                                     -- "sort"
def kConst    : Array UInt8 := #[0x63, 0x6F, 0x6E, 0x73, 0x74]                               -- "const"
def kApp      : Array UInt8 := #[0x61, 0x70, 0x70]                                           -- "app"
def kLam      : Array UInt8 := #[0x6C, 0x61, 0x6D]                                           -- "lam"
def kForallE  : Array UInt8 := #[0x66, 0x6F, 0x72, 0x61, 0x6C, 0x6C, 0x45]                   -- "forallE"
def kLetE     : Array UInt8 := #[0x6C, 0x65, 0x74, 0x45]                                     -- "letE"
def kProj     : Array UInt8 := #[0x70, 0x72, 0x6F, 0x6A]                                     -- "proj"
def kNatVal   : Array UInt8 := #[0x6E, 0x61, 0x74, 0x56, 0x61, 0x6C]                         -- "natVal"
def kStrVal   : Array UInt8 := #[0x73, 0x74, 0x72, 0x56, 0x61, 0x6C]                         -- "strVal"
def kMData    : Array UInt8 := #[0x6D, 0x64, 0x61, 0x74, 0x61]                               -- "mdata"
def kUs       : Array UInt8 := #[0x75, 0x73]                                                 -- "us"
def kFn       : Array UInt8 := #[0x66, 0x6E]                                                 -- "fn"
def kArg      : Array UInt8 := #[0x61, 0x72, 0x67]                                           -- "arg"
def kType     : Array UInt8 := #[0x74, 0x79, 0x70, 0x65]                                     -- "type"
def kBody     : Array UInt8 := #[0x62, 0x6F, 0x64, 0x79]                                     -- "body"
def kValue    : Array UInt8 := #[0x76, 0x61, 0x6C, 0x75, 0x65]                               -- "value"
def kNondep   : Array UInt8 := #[0x6E, 0x6F, 0x6E, 0x64, 0x65, 0x70]                         -- "nondep"
def kTypeName : Array UInt8 := #[0x74, 0x79, 0x70, 0x65, 0x4E, 0x61, 0x6D, 0x65]             -- "typeName"
def kIdx      : Array UInt8 := #[0x69, 0x64, 0x78]                                           -- "idx"
def kStruct   : Array UInt8 := #[0x73, 0x74, 0x72, 0x75, 0x63, 0x74]                         -- "struct"
def kExpr     : Array UInt8 := #[0x65, 0x78, 0x70, 0x72]                                     -- "expr"
def kDef      : Array UInt8 := #[0x64, 0x65, 0x66]                                           -- "def"
def kThm      : Array UInt8 := #[0x74, 0x68, 0x6D]                                           -- "thm"
def kOpaque   : Array UInt8 := #[0x6F, 0x70, 0x61, 0x71, 0x75, 0x65]                         -- "opaque"
def kAxiom    : Array UInt8 := #[0x61, 0x78, 0x69, 0x6F, 0x6D]                               -- "axiom"
def kQuot     : Array UInt8 := #[0x71, 0x75, 0x6F, 0x74]                                     -- "quot"
def kInductive : Array UInt8 := #[0x69, 0x6E, 0x64, 0x75, 0x63, 0x74, 0x69, 0x76, 0x65]      -- "inductive"
def kLevelParams : Array UInt8 := #[0x6C, 0x65, 0x76, 0x65, 0x6C, 0x50, 0x61, 0x72, 0x61, 0x6D, 0x73]
def kHints    : Array UInt8 := #[0x68, 0x69, 0x6E, 0x74, 0x73]                               -- "hints"
def kSafety   : Array UInt8 := #[0x73, 0x61, 0x66, 0x65, 0x74, 0x79]                         -- "safety"
def kIsUnsafe : Array UInt8 := #[0x69, 0x73, 0x55, 0x6E, 0x73, 0x61, 0x66, 0x65]             -- "isUnsafe"
def kSafe     : Array UInt8 := #[0x73, 0x61, 0x66, 0x65]                                     -- "safe"
def kAbbrev   : Array UInt8 := #[0x61, 0x62, 0x62, 0x72, 0x65, 0x76]                         -- "abbrev"
def kRegular  : Array UInt8 := #[0x72, 0x65, 0x67, 0x75, 0x6C, 0x61, 0x72]                   -- "regular"
def kTypes    : Array UInt8 := #[0x74, 0x79, 0x70, 0x65, 0x73]                               -- "types"
def kCtors    : Array UInt8 := #[0x63, 0x74, 0x6F, 0x72, 0x73]                               -- "ctors"
def kRecs     : Array UInt8 := #[0x72, 0x65, 0x63, 0x73]                                     -- "recs"
def kNumParams : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x50, 0x61, 0x72, 0x61, 0x6D, 0x73]
def kNumFields : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x46, 0x69, 0x65, 0x6C, 0x64, 0x73]
def kInduct   : Array UInt8 := #[0x69, 0x6E, 0x64, 0x75, 0x63, 0x74]
def kKind     : Array UInt8 := #[0x6B, 0x69, 0x6E, 0x64]
def kBinderInfo : Array UInt8 := #[0x62, 0x69, 0x6E, 0x64, 0x65, 0x72, 0x49, 0x6E, 0x66, 0x6F]

-- Canonical Lean role names (zero `String`, matched purely by `(parent, bytes)`)
def nmNat        : Array UInt8 := #[0x4E, 0x61, 0x74]
def nmZero       : Array UInt8 := #[0x7A, 0x65, 0x72, 0x6F]
def nmSucc       : Array UInt8 := #[0x73, 0x75, 0x63, 0x63]
def nmRec        : Array UInt8 := #[0x72, 0x65, 0x63]
def nmBool       : Array UInt8 := #[0x42, 0x6F, 0x6F, 0x6C]
def nmFalseCap   : Array UInt8 := #[0x46, 0x61, 0x6C, 0x73, 0x65]
def nmFalseLow   : Array UInt8 := #[0x66, 0x61, 0x6C, 0x73, 0x65]
def nmTrueLow    : Array UInt8 := #[0x74, 0x72, 0x75, 0x65]
def nmEq         : Array UInt8 := #[0x45, 0x71]
def nmRefl       : Array UInt8 := #[0x72, 0x65, 0x66, 0x6C]
def nmPUnit      : Array UInt8 := #[0x50, 0x55, 0x6E, 0x69, 0x74]
def nmUnit       : Array UInt8 := #[0x75, 0x6E, 0x69, 0x74]
def nmEmpty      : Array UInt8 := #[0x45, 0x6D, 0x70, 0x74, 0x79]
def nmQuot       : Array UInt8 := #[0x51, 0x75, 0x6F, 0x74]
def nmMk         : Array UInt8 := #[0x6D, 0x6B]
def nmLift       : Array UInt8 := #[0x6C, 0x69, 0x66, 0x74]
def nmInd        : Array UInt8 := #[0x69, 0x6E, 0x64]
def nmSound      : Array UInt8 := #[0x73, 0x6F, 0x75, 0x6E, 0x64]
def nmPropext    : Array UInt8 := #[0x70, 0x72, 0x6F, 0x70, 0x65, 0x78, 0x74]
def nmClassical  : Array UInt8 := #[0x43, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x63, 0x61, 0x6C]
def nmChoice     : Array UInt8 := #[0x63, 0x68, 0x6F, 0x69, 0x63, 0x65]
def nmSorryAx    : Array UInt8 := #[0x73, 0x6F, 0x72, 0x72, 0x79, 0x41, 0x78]
def nmString     : Array UInt8 := #[0x53, 0x74, 0x72, 0x69, 0x6E, 0x67]
def nmOfList     : Array UInt8 := #[0x6F, 0x66, 0x4C, 0x69, 0x73, 0x74]
def nmList       : Array UInt8 := #[0x4C, 0x69, 0x73, 0x74]
def nmNil        : Array UInt8 := #[0x6E, 0x69, 0x6C]
def nmCons       : Array UInt8 := #[0x63, 0x6F, 0x6E, 0x73]
def nmChar       : Array UInt8 := #[0x43, 0x68, 0x61, 0x72]
def nmOfNat      : Array UInt8 := #[0x6F, 0x66, 0x4E, 0x61, 0x74]
def nmAnd        : Array UInt8 := #[0x41, 0x6E, 0x64]
def nmIntro      : Array UInt8 := #[0x69, 0x6E, 0x74, 0x72, 0x6F]

/-! ## `diesis`-Style Direct Export-ID Bulk Tables + `12 B/node` Lazy `ProofExportTable` -/

/-- Special pinned-name classification marker for `sorryAx` (tolerated as declaration, never installed!). -/
def cidSorryAxMarker : ConstId := 0xFFFFFFF0

/-- Direct export-ID indexed `Name` table (`0 = anonymous`). -/
structure ExportNameTable where
  parent    : Array UInt32
  hash32    : Array UInt32
  nsGroup   : Array UInt32
  pinnedCid : Array UInt32   -- pinned `0..49`, `cidSorryAxMarker`, or `notFound32`
  assigned  : Array UInt32   -- assigned `ConstId` once declared (`notFound32` if undeclared)
  isClassNm : Array UInt8    -- `1` if name is top-level `Classical`
  deriving Inhabited

namespace ExportNameTable

def empty (cap : Nat := 256) : ExportNameTable :=
  { parent    := (envEmptyU32 cap).push 0
    hash32    := (envEmptyU32 cap).push (0x13579BDF : UInt32)
    nsGroup   := (envEmptyU32 cap).push 1
    pinnedCid := (envEmptyU32 cap).push notFound32
    assigned  := (envEmptyU32 cap).push notFound32
    isClassNm := (envEmptyU8 cap).push 0 }

@[inline] def size (t : ExportNameTable) : Nat := t.parent.size

def recognizePinned (t : ExportNameTable) (preIdx : Nat) (seg : Array UInt8) : ConstId × Bool :=
  if Nat.beq preIdx 0 then
    if eqBytesArr seg nmNat then (cidNat, false)
    else if eqBytesArr seg nmBool then (cidBool, false)
    else if eqBytesArr seg nmEq then (cidEq, false)
    else if eqBytesArr seg nmPUnit then (cidPUnit, false)
    else if eqBytesArr seg nmEmpty then (cidEmpty, false)
    else if eqBytesArr seg nmFalseCap then (cidFalse, false)
    else if eqBytesArr seg nmQuot then (cidQuot, false)
    else if eqBytesArr seg nmPropext then (cidPropext, false)
    else if eqBytesArr seg nmSorryAx then (cidSorryAxMarker, false)
    else if eqBytesArr seg nmString then (cidString, false)
    else if eqBytesArr seg nmList then (cidList, false)
    else if eqBytesArr seg nmChar then (cidChar, false)
    else if eqBytesArr seg nmAnd then (cidAnd, false)
    else if eqBytesArr seg nmClassical then (notFound32, true)
    else (notFound32, false)
  else
    let pPin := t.pinnedCid.getD preIdx notFound32
    if pPin == cidNat then
      if eqBytesArr seg nmZero then (cidNatZero, false)
      else if eqBytesArr seg nmSucc then (cidNatSucc, false)
      else if eqBytesArr seg nmRec then (cidNatRec, false)
      else (notFound32, false)
    else if pPin == cidBool then
      if eqBytesArr seg nmFalseLow then (cidBoolFalse, false)
      else if eqBytesArr seg nmTrueLow then (cidBoolTrue, false)
      else if eqBytesArr seg nmRec then (cidBoolRec, false)
      else (notFound32, false)
    else if pPin == cidEq then
      if eqBytesArr seg nmRefl then (cidEqRefl, false)
      else if eqBytesArr seg nmRec then (cidEqRec, false)
      else (notFound32, false)
    else if pPin == cidPUnit then
      if eqBytesArr seg nmUnit then (cidPUnitUnit, false)
      else if eqBytesArr seg nmRec then (cidPUnitRec, false)
      else (notFound32, false)
    else if pPin == cidEmpty then
      if eqBytesArr seg nmRec then (cidEmptyRec, false)
      else (notFound32, false)
    else if pPin == cidFalse then
      if eqBytesArr seg nmRec then (cidFalseRec, false)
      else (notFound32, false)
    else if pPin == cidQuot then
      if eqBytesArr seg nmMk then (cidQuotMk, false)
      else if eqBytesArr seg nmLift then (cidQuotLift, false)
      else if eqBytesArr seg nmInd then (cidQuotInd, false)
      else if eqBytesArr seg nmSound then (cidQuotSound, false)
      else (notFound32, false)
    else if pPin == cidString then
      if eqBytesArr seg nmOfList then (cidStringOfList, false)
      else (notFound32, false)
    else if pPin == cidList then
      if eqBytesArr seg nmNil then (cidListNil, false)
      else if eqBytesArr seg nmCons then (cidListCons, false)
      else (notFound32, false)
    else if pPin == cidChar then
      if eqBytesArr seg nmOfNat then (cidCharOfNat, false)
      else (notFound32, false)
    else if pPin == cidAnd then
      if eqBytesArr seg nmIntro then (cidAndIntro, false)
      else if eqBytesArr seg nmRec then (cidAndRec, false)
      else (notFound32, false)
    else if t.isClassNm.getD preIdx 0 == (1 : UInt8) && eqBytesArr seg nmChoice then
      (cidChoice, false)
    else (notFound32, false)

def pushStr (t : ExportNameTable) (preIdx : Nat) (seg : Array UInt8) : ExportNameTable :=
  let ph := t.hash32.getD preIdx (0x13579BDF : UInt32)
  let h := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 ph (0x2E : UInt32))
  let ng :=
    if isGeneratedComponent seg 0 seg.size then t.nsGroup.getD preIdx (1 : UInt32)
    else if Nat.beq preIdx 0 then hashToNsGroup23 h
    else hashToNsGroup23 ph
  let (pin, isCls) := t.recognizePinned preIdx seg
  { parent    := t.parent.push (UInt32.ofNat preIdx)
    hash32    := t.hash32.push h
    nsGroup   := t.nsGroup.push ng
    pinnedCid := t.pinnedCid.push pin
    assigned  := t.assigned.push notFound32
    isClassNm := t.isClassNm.push (if isCls then (1 : UInt8) else (0 : UInt8)) }

def pushNum (t : ExportNameTable) (preIdx numVal : Nat) : ExportNameTable :=
  let ph := t.hash32.getD preIdx (0x13579BDF : UInt32)
  let h := mixHash32 ph (UInt32.ofNat numVal)
  let ng := t.nsGroup.getD preIdx (1 : UInt32)
  { parent    := t.parent.push (UInt32.ofNat preIdx)
    hash32    := t.hash32.push h
    nsGroup   := t.nsGroup.push ng
    pinnedCid := t.pinnedCid.push notFound32
    assigned  := t.assigned.push notFound32
    isClassNm := t.isClassNm.push 0 }

/-- Deterministic 64-byte `Address` derived from a name's hash + export index (for `Key .anon`). -/
def keyOfName (t : ExportNameTable) (nameIdx : Nat) (cid : ConstId) : Key .anon :=
  match cidToRole? cid with
  | some r => .role r
  | none =>
    let h := t.hash32.getD nameIdx 1
    let idx32 := UInt32.ofNat nameIdx
    let b0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) h) idx32
    let b1 := appendU8ArrLoop (mkFillU8 56 0) 56 0 b0
    .id ⟨ByteArray.mk b1⟩

end ExportNameTable

/-- Direct export-ID indexed `Level` table (`0 = zero`, `1 = succ`, `2 = max`, `3 = imax`, `4 = param(nameIdx)`). -/
structure ExportLevelTable where
  tag : Array UInt32
  op0 : Array UInt32
  op1 : Array UInt32
  deriving Inhabited

namespace ExportLevelTable

def empty (cap : Nat := 128) : ExportLevelTable :=
  { tag := (envEmptyU32 cap).push 0
    op0 := (envEmptyU32 cap).push 0
    op1 := (envEmptyU32 cap).push 0 }

@[inline] def size (t : ExportLevelTable) : Nat := t.tag.size

def push (t : ExportLevelTable) (tg a b : UInt32) : ExportLevelTable :=
  { tag := t.tag.push tg, op0 := t.op0.push a, op1 := t.op1.push b }

end ExportLevelTable

/-- Compact **`12 B/node`** read-only lazy `ProofExportTable` (`tag`, `op0`, `op1`)
holding every `{"ie":idx,...}` expression record in direct export-ID order so `.thm`
proof bodies never bloat `PhaseA` `EnvExprSoA` (`con-ix-06-design.md` §3.1).

Tags: `0=bvar`, `1=sort`, `2=const`, `3=app`, `4=lam`, `5=forallE`, `6=letE`,
`7=proj`, `8=natVal`, `9=strVal`, `10=mdata(alias)`. -/
structure ProofExportTable where
  tag      : Array UInt32
  op0      : Array UInt32
  op1      : Array UInt32
  extra0   : Array UInt32   -- letE: val; proj: sub
  extra1   : Array UInt32   -- letE: body; proj: structNameIdx
  lvlArgs  : Array UInt32   -- flat list of export level IDs for `const`
  natPool  : Array Nat
  strOff   : Array UInt32
  strLen   : Array UInt32
  strBytes : Array UInt8
  deriving Inhabited

namespace ProofExportTable

def empty (cap : Nat := 256) : ProofExportTable :=
  { tag      := envEmptyU32 cap
    op0      := envEmptyU32 cap
    op1      := envEmptyU32 cap
    extra0   := envEmptyU32 32
    extra1   := envEmptyU32 32
    lvlArgs  := envEmptyU32 64
    natPool  := envEmptyNat 16 cap
    strOff   := envEmptyU32 16
    strLen   := envEmptyU32 16
    strBytes := envEmptyU8 64 }

@[inline] def size (t : ProofExportTable) : Nat := t.tag.size

def pushNode (t : ProofExportTable) (tg a b : UInt32) : ProofExportTable :=
  { t with tag := t.tag.push tg, op0 := t.op0.push a, op1 := t.op1.push b }

end ProofExportTable

/-! ## Materializing Export Levels & Expressions (Phase A `EnvExprSoA` & Phase B `ScratchExprSoA`) -/

def findLvlParamIdxLoop (lps : Array UInt32) (nameIdx : UInt32) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble lps.size i then notFound32
    else if lps.getD i notFound32 == nameIdx then UInt32.ofNat i
    else findLvlParamIdxLoop lps nameIdx rem (i + 1)

def matExportLvlToEnv (lvls : ExportLevelTable) (lps : Array UInt32) :
    Nat → Nat → EnvLevelSoA → Bool × EnvLevelSoA × LevelId
  | 0, _, el => (false, el, 0)
  | fuel + 1, idx, el =>
    if !Nat.blt idx lvls.size then (false, el, 0)
    else
      let tg := lvls.tag.getD idx 0
      let a0 := (lvls.op0.getD idx 0).toNat
      let a1 := (lvls.op1.getD idx 0).toNat
      if tg == (0 : UInt32) then (true, el, 0)
      else if tg == (1 : UInt32) then
        let (ok, el1, u) := matExportLvlToEnv lvls lps fuel a0 el
        if !ok then (false, el1, 0)
        else
          let (el2, su) := el1.mkSucc u
          (!isSentinel32 su, el2, su)
      else if tg == (2 : UInt32) then
        let (ok1, el1, u) := matExportLvlToEnv lvls lps fuel a0 el
        if !ok1 then (false, el1, 0)
        else
          let (ok2, el2, v) := matExportLvlToEnv lvls lps fuel a1 el1
          if !ok2 then (false, el2, 0)
          else
            let (el3, m) := el2.mkMax u v
            (!isSentinel32 m, el3, m)
      else if tg == (3 : UInt32) then
        let (ok1, el1, u) := matExportLvlToEnv lvls lps fuel a0 el
        if !ok1 then (false, el1, 0)
        else
          let (ok2, el2, v) := matExportLvlToEnv lvls lps fuel a1 el1
          if !ok2 then (false, el2, 0)
          else
            let (el3, m) := el2.mkIMax u v
            (!isSentinel32 m, el3, m)
      else if tg == (4 : UInt32) then
        let pIdx := findLvlParamIdxLoop lps (UInt32.ofNat a0) lps.size 0
        if pIdx == notFound32 then (false, el, 0)
        else
          let (el1, u) := el.mkParam pIdx
          (!isSentinel32 u, el1, u)
      else (false, el, 0)

def matExportLvlToScratch (lvls : ExportLevelTable) (lps : Array UInt32) (epoch : UInt32) :
    Nat → Nat → ConIxArena → Bool × ConIxArena × LevelId
  | 0, _, a => (false, a, 0)
  | fuel + 1, idx, a =>
    if !Nat.blt idx lvls.size then (false, a, 0)
    else
      let tg := lvls.tag.getD idx 0
      let a0 := (lvls.op0.getD idx 0).toNat
      let a1 := (lvls.op1.getD idx 0).toNat
      if tg == (0 : UInt32) then (true, a, 0)
      else if tg == (1 : UInt32) then
        let (ok, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if !ok then (false, a1', 0)
        else
          let (a2, su) := a1'.mkLvlSucc u epoch
          (!isSentinel32 su, a2, su)
      else if tg == (2 : UInt32) then
        let (ok1, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if !ok1 then (false, a1', 0)
        else
          let (ok2, a2, v) := matExportLvlToScratch lvls lps epoch fuel a1 a1'
          if !ok2 then (false, a2, 0)
          else
            let (a3, m) := a2.mkLvlMax u v epoch
            (!isSentinel32 m, a3, m)
      else if tg == (3 : UInt32) then
        let (ok1, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if !ok1 then (false, a1', 0)
        else
          let (ok2, a2, v) := matExportLvlToScratch lvls lps epoch fuel a1 a1'
          if !ok2 then (false, a2, 0)
          else
            let (a3, m) := a2.mkLvlIMax u v epoch
            (!isSentinel32 m, a3, m)
      else if tg == (4 : UInt32) then
        let pIdx := findLvlParamIdxLoop lps (UInt32.ofNat a0) lps.size 0
        if pIdx == notFound32 then (false, a, 0)
        else
          let (a1', u) := a.mkLvlParam pIdx epoch
          (!isSentinel32 u, a1', u)
      else (false, a, 0)

/-- Materialize an expression `ie` from `ProofExportTable` into `PhaseA` `EnvExprSoA`,
tracking `maxDepKey` across referenced constants in the same walk! -/
def matExportExprToEnv (names : ExportNameTable) (lvls : ExportLevelTable)
    (pt : ProofExportTable) (lps : Array UInt32) :
    Nat → Nat → ConIxEnv → UInt32 → Bool × ConIxEnv × ExprId × UInt32
  | 0, _, env, depMax => (false, env, nullHandle, depMax)
  | fuel + 1, idx, env, depMax =>
    if !Nat.blt idx pt.size then (false, env, nullHandle, depMax)
    else
      let tg := pt.tag.getD idx 0
      let a0 := pt.op0.getD idx 0
      let a1 := pt.op1.getD idx 0
      if tg == (0 : UInt32) then
        let (e1, id) := env.mkBVar a0
        (!isSentinel32 id, e1, id, depMax)
      else if tg == (1 : UInt32) then
        let (ok, l1, u) := matExportLvlToEnv lvls lps 64 a0.toNat env.levels
        if !ok then (false, { env with levels := l1 }, nullHandle, depMax)
        else
          let (e1, id) := ({ env with levels := l1 }).mkSort u
          (!isSentinel32 id, e1, id, depMax)
      else if tg == (2 : UInt32) then
        let cid := names.assigned.getD a0.toNat notFound32
        if cid == notFound32 || cid == cidSorryAxMarker then (false, env, nullHandle, depMax)
        else
          let lSt := lvlSliceStart a1
          let lLn := lvlSliceLen a1
          let rec gatherUs : Nat → Nat → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
            | 0, _, el, acc => (true, el, acc)
            | r + 1, j, el, acc =>
              let lid := (pt.lvlArgs.getD (lSt + j) 0).toNat
              let (okU, el1, u) := matExportLvlToEnv lvls lps 64 lid el
              if !okU then (false, el1, acc)
              else gatherUs r (j + 1) el1 (acc.push u)
          let (okUs, lvls1, us) := gatherUs lLn 0 env.levels (emptyU32 lLn)
          if !okUs then (false, { env with levels := lvls1 }, nullHandle, depMax)
          else
            let depMax' := u32Max depMax (env.consts.maxDepKeyAt cid)
            let (e1, id) := ({ env with levels := lvls1 }).mkConst cid us
            (!isSentinel32 id, e1, id, depMax')
      else if tg == (3 : UInt32) then
        let (ok1, e1, fid, dm1) := matExportExprToEnv names lvls pt lps fuel a0.toNat env depMax
        if !ok1 then (false, e1, nullHandle, dm1)
        else
          let (ok2, e2, aid, dm2) := matExportExprToEnv names lvls pt lps fuel a1.toNat e1 dm1
          if !ok2 then (false, e2, nullHandle, dm2)
          else
            let (e3, id) := e2.mkApp fid aid
            (!isSentinel32 id, e3, id, dm2)
      else if tg == (4 : UInt32) || tg == (5 : UInt32) then
        let (ok1, e1, tid, dm1) := matExportExprToEnv names lvls pt lps fuel a0.toNat env depMax
        if !ok1 then (false, e1, nullHandle, dm1)
        else
          let (ok2, e2, bid, dm2) := matExportExprToEnv names lvls pt lps fuel a1.toNat e1 dm1
          if !ok2 then (false, e2, nullHandle, dm2)
          else
            let (e3, id) :=
              if tg == (4 : UInt32) then e2.mkLam tid bid (inferEnvLamPwCode e2 tid bid)
              else e2.mkForallE tid bid (inferEnvBinderPwCode e2 tid bid)
            (!isSentinel32 id, e3, id, dm2)
      else if tg == (6 : UInt32) then
        let valIdx := (pt.extra0.getD a1.toNat 0).toNat
        let bodyIdx := (pt.extra1.getD a1.toNat 0).toNat
        let (ok1, e1, tid, dm1) := matExportExprToEnv names lvls pt lps fuel a0.toNat env depMax
        if !ok1 then (false, e1, nullHandle, dm1)
        else
          let (ok2, e2, vid, dm2) := matExportExprToEnv names lvls pt lps fuel valIdx e1 dm1
          if !ok2 then (false, e2, nullHandle, dm2)
          else
            let (ok3, e3, bid, dm3) := matExportExprToEnv names lvls pt lps fuel bodyIdx e2 dm2
            if !ok3 then (false, e3, nullHandle, dm3)
            else
              let (e4, id) := e3.mkLetE tid vid bid
              (!isSentinel32 id, e4, id, dm3)
      else if tg == (7 : UInt32) then
        let subIdx := (pt.extra0.getD a1.toNat 0).toNat
        let sNameIdx := (pt.extra1.getD a1.toNat 0).toNat
        let scid := names.assigned.getD sNameIdx notFound32
        if scid == notFound32 then (false, env, nullHandle, depMax)
        else
          let (ok1, e1, sid, dm1) := matExportExprToEnv names lvls pt lps fuel subIdx env depMax
          if !ok1 then (false, e1, nullHandle, dm1)
          else
            let (e2, id) := e1.mkProj scid a0 sid
            (!isSentinel32 id, e2, id, u32Max dm1 (e1.consts.maxDepKeyAt scid))
      else if tg == (8 : UInt32) then
        let v := pt.natPool.getD a0.toNat 0
        let (e1, id) := env.mkNatLit v
        (!isSentinel32 id, e1, id, depMax)
      else if tg == (9 : UInt32) then
        let sOff := (pt.strOff.getD a0.toNat 0).toNat
        let sLen := (pt.strLen.getD a0.toNat 0).toNat
        let (e1, id) := env.mkStrLit (bsSliceU8 pt.strBytes sOff sLen)
        (!isSentinel32 id, e1, id, depMax)
      else if tg == (10 : UInt32) then
        matExportExprToEnv names lvls pt lps fuel a0.toNat env depMax
      else (false, env, nullHandle, depMax)

/-- Phase-B lazy decoder: materializes a theorem's proof body `valExportId` from the
read-only `ProofExportTable` straight into worker-local `ScratchExprSoA` (`bit 29 = 1`)
with ZERO writes to `PhaseA`! -/
def matExportExprToScratch (names : ExportNameTable) (lvls : ExportLevelTable)
    (pt : ProofExportTable) (lps : Array UInt32) (epoch : UInt32) :
    Nat → Nat → ConIxArena → Bool × ConIxArena × ExprId
  | 0, _, a => (false, a, nullHandle)
  | fuel + 1, idx, a =>
    if !Nat.blt idx pt.size then (false, a, nullHandle)
    else
      let tg := pt.tag.getD idx 0
      let a0 := pt.op0.getD idx 0
      let a1 := pt.op1.getD idx 0
      if tg == (0 : UInt32) then
        let (a1', id) := a.mkBVar a0 epoch
        (!isSentinel32 id, a1', id)
      else if tg == (1 : UInt32) then
        let (ok, a1', u) := matExportLvlToScratch lvls lps epoch 64 a0.toNat a
        if !ok then (false, a1', nullHandle)
        else
          let (a2, id) := a1'.mkSort u epoch
          (!isSentinel32 id, a2, id)
      else if tg == (2 : UInt32) then
        let cid := names.assigned.getD a0.toNat notFound32
        if cid == notFound32 || cid == cidSorryAxMarker then (false, a, nullHandle)
        else
          let lSt := lvlSliceStart a1
          let lLn := lvlSliceLen a1
          let rec gatherUs : Nat → Nat → ConIxArena → Array LevelId → Bool × ConIxArena × Array LevelId
            | 0, _, ar, acc => (true, ar, acc)
            | r + 1, j, ar, acc =>
              let lid := (pt.lvlArgs.getD (lSt + j) 0).toNat
              let (okU, ar1, u) := matExportLvlToScratch lvls lps epoch 64 lid ar
              if !okU then (false, ar1, acc)
              else gatherUs r (j + 1) ar1 (acc.push u)
          let (okUs, a1', us) := gatherUs lLn 0 a (emptyU32 lLn)
          if !okUs then (false, a1', nullHandle)
          else
            let (a2, id) := a1'.mkConst cid us epoch
            (!isSentinel32 id, a2, id)
      else if tg == (3 : UInt32) then
        let (ok1, a1', fid) := matExportExprToScratch names lvls pt lps epoch fuel a0.toNat a
        if !ok1 then (false, a1', nullHandle)
        else
          let (ok2, a2, aid) := matExportExprToScratch names lvls pt lps epoch fuel a1.toNat a1'
          if !ok2 then (false, a2, nullHandle)
          else
            let (a3, id) := a2.mkApp fid aid epoch
            (!isSentinel32 id, a3, id)
      else if tg == (4 : UInt32) || tg == (5 : UInt32) then
        let (ok1, a1', tid) := matExportExprToScratch names lvls pt lps epoch fuel a0.toNat a
        if !ok1 then (false, a1', nullHandle)
        else
          let (ok2, a2, bid) := matExportExprToScratch names lvls pt lps epoch fuel a1.toNat a1'
          if !ok2 then (false, a2, nullHandle)
          else
            let (a3, id) :=
              if tg == (4 : UInt32) then a2.mkLam tid bid (inferScratchLamPwCode a2 tid bid) epoch
              else a2.mkForallE tid bid (inferScratchBinderPwCode a2 tid bid) epoch
            (!isSentinel32 id, a3, id)
      else if tg == (6 : UInt32) then
        let valIdx := (pt.extra0.getD a1.toNat 0).toNat
        let bodyIdx := (pt.extra1.getD a1.toNat 0).toNat
        let (ok1, a1', tid) := matExportExprToScratch names lvls pt lps epoch fuel a0.toNat a
        if !ok1 then (false, a1', nullHandle)
        else
          let (ok2, a2, vid) := matExportExprToScratch names lvls pt lps epoch fuel valIdx a1'
          if !ok2 then (false, a2, nullHandle)
          else
            let (ok3, a3, bid) := matExportExprToScratch names lvls pt lps epoch fuel bodyIdx a2
            if !ok3 then (false, a3, nullHandle)
            else
              let (a4, id) := a3.mkLetE tid vid bid epoch
              (!isSentinel32 id, a4, id)
      else if tg == (7 : UInt32) then
        let subIdx := (pt.extra0.getD a1.toNat 0).toNat
        let sNameIdx := (pt.extra1.getD a1.toNat 0).toNat
        let scid := names.assigned.getD sNameIdx notFound32
        if scid == notFound32 then (false, a, nullHandle)
        else
          let (ok1, a1', sid) := matExportExprToScratch names lvls pt lps epoch fuel subIdx a
          if !ok1 then (false, a1', nullHandle)
          else
            let (a2, id) := a1'.mkProj scid a0 sid epoch
            (!isSentinel32 id, a2, id)
      else if tg == (8 : UInt32) then
        let v := pt.natPool.getD a0.toNat 0
        let (a1', id) := a.mkNatLit v epoch
        (!isSentinel32 id, a1', id)
      else if tg == (9 : UInt32) then
        let sOff := (pt.strOff.getD a0.toNat 0).toNat
        let sLen := (pt.strLen.getD a0.toNat 0).toNat
        let (a1', id) := a.mkStrLit (bsSliceU8 pt.strBytes sOff sLen) epoch
        (!isSentinel32 id, a1', id)
      else if tg == (10 : UInt32) then
        matExportExprToScratch names lvls pt lps epoch fuel a0.toNat a
      else (false, a, nullHandle)

/-! ## NDJSON Ingestion State & Canonical Byte-Template Fast Path + JSON Fallback -/

structure ExportLoadState where
  status        : UInt32 := arenaAccept  -- `0 = OK`, `1 = REJECT`, `2 = DECLINE`
  hasMeta       : Bool   := false
  allowAxioms   : Bool   := false
  nextUserCid   : UInt32 := cidFirstUser
  declSeq       : UInt32 := 0
  curCaps       : UInt32 := 0
  names         : ExportNameTable  := ExportNameTable.empty 256
  levels        : ExportLevelTable := ExportLevelTable.empty 128
  proofTbl      : ProofExportTable := ProofExportTable.empty 256
  env           : ConIxEnv         := ConIxEnv.empty 128 256
  taskNs        : Array UInt32     := emptyU32 64
  taskLpsOff    : Array UInt32     := emptyU32 64
  taskLpsLen    : Array UInt32     := emptyU32 64
  taskLpsPool   : Array UInt32     := emptyU32 64
  perm          : Array UInt32     := emptyU32 0
  deriving Inhabited

def extractNatArrLoop (elems : Array JVal) (maxBound : Nat) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble elems.size i then (true, acc)
    else
      match elems.getD i .jNull with
      | .jNat n =>
        if Nat.blt n maxBound then extractNatArrLoop elems maxBound rem (i + 1) (acc.push (UInt32.ofNat n))
        else (false, acc)
      | _ => (false, acc)

/-- Fast-path byte-template matcher for canonical `{"in":N,"str":{"pre":P,"str":"..."}}`
and `{"in":N,"num":{"pre":P,"i":M}}`. Returns `some st'` on fast-path match, `none` to
fall back to full JSON parser! -/
def tryFastNameLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  -- Must start with `{"in":`
  if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x6E, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.names.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A, 0x7B, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A] e p1 then
      -- `,"str":{"pre":`
      let (okPre, pre, p2) := parseJsonNat bs e (p1 + 14) 16
      if !okPre || !Nat.blt pre st.names.size then none
      else if !matchBytesAt bs #[0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A] e p2 then none
      else
        let (okS, so, sl, p3) := parseSimpleJsonStr bs e (p2 + 7)
        if !okS || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else some { st with names := st.names.pushStr pre (bsSliceU8 bs so sl) }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6E, 0x75, 0x6D, 0x22, 0x3A, 0x7B, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A] e p1 then
      -- `,"num":{"pre":`
      let (okPre, pre, p2) := parseJsonNat bs e (p1 + 14) 16
      if !okPre || !Nat.blt pre st.names.size then none
      else if !matchBytesAt bs #[0x2C, 0x22, 0x69, 0x22, 0x3A] e p2 then none
      else
        let (okN, nv, p3) := parseJsonNat bs e (p2 + 5) 20
        if !okN || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else some { st with names := st.names.pushNum pre nv }
    else none

/-- Fast-path byte-template matcher for canonical `{"il":N,"succ":A}` / `max` / `imax` / `param`. -/
def tryFastLevelLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x6C, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.levels.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x75, 0x63, 0x63, 0x22, 0x3A] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 8) 16
      if !okA || !Nat.blt a st.levels.size || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else some { st with levels := st.levels.push 1 (UInt32.ofNat a) 0 }
    else if matchBytesAt bs #[0x2C, 0x22, 0x70, 0x61, 0x72, 0x61, 0x6D, 0x22, 0x3A] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 9) 16
      if !okA || !Nat.blt a st.names.size || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else some { st with levels := st.levels.push 4 (UInt32.ofNat a) 0 }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6D, 0x61, 0x78, 0x22, 0x3A, 0x5B] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 8) 16
      if !okA || !Nat.blt a st.levels.size || bs.getD p2 0 != (0x2C : UInt8) then none
      else
        let (okB, b, p3) := parseJsonNat bs e (p2 + 1) 16
        if !okB || !Nat.blt b st.levels.size || !matchBytesAt bs #[0x5D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else some { st with levels := st.levels.push 2 (UInt32.ofNat a) (UInt32.ofNat b) }
    else if matchBytesAt bs #[0x2C, 0x22, 0x69, 0x6D, 0x61, 0x78, 0x22, 0x3A, 0x5B] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 9) 16
      if !okA || !Nat.blt a st.levels.size || bs.getD p2 0 != (0x2C : UInt8) then none
      else
        let (okB, b, p3) := parseJsonNat bs e (p2 + 1) 16
        if !okB || !Nat.blt b st.levels.size || !matchBytesAt bs #[0x5D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else some { st with levels := st.levels.push 3 (UInt32.ofNat a) (UInt32.ofNat b) }
    else none

/-- Fast-path byte-template matcher for canonical `{"ie":N,"bvar":K}` / `"sort":U` / `"app":{"fn":F,"arg":A}` / `"natVal":"..."`. -/
def tryFastExprLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x65, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.proofTbl.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x62, 0x76, 0x61, 0x72, 0x22, 0x3A] e p1 then
      let (okB, bv, p2) := parseJsonNat bs e (p1 + 8) 16
      if !okB || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else some { st with proofTbl := st.proofTbl.pushNode 0 (UInt32.ofNat bv) 0 }
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x6F, 0x72, 0x74, 0x22, 0x3A] e p1 then
      let (okU, u, p2) := parseJsonNat bs e (p1 + 8) 16
      if !okU || !Nat.blt u st.levels.size || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else some { st with proofTbl := st.proofTbl.pushNode 1 (UInt32.ofNat u) 0 }
    else if matchBytesAt bs #[0x2C, 0x22, 0x61, 0x70, 0x70, 0x22, 0x3A, 0x7B, 0x22, 0x66, 0x6E, 0x22, 0x3A] e p1 then
      let (okF, f, p2) := parseJsonNat bs e (p1 + 13) 16
      if !okF || !Nat.blt f st.proofTbl.size || !matchBytesAt bs #[0x2C, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A] e p2 then none
      else
        let (okA, a, p3) := parseJsonNat bs e (p2 + 7) 16
        if !okA || !Nat.blt a st.proofTbl.size || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else some { st with proofTbl := st.proofTbl.pushNode 3 (UInt32.ofNat f) (UInt32.ofNat a) }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6E, 0x61, 0x74, 0x56, 0x61, 0x6C, 0x22, 0x3A] e p1 then
      let (okN, v, p2) := parseQuotedBigNat bs e (p1 + 10)
      if !okN || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let pIdx := st.proofTbl.natPool.size
        let pt1 := { st.proofTbl with natPool := st.proofTbl.natPool.push v }
        some { st with proofTbl := pt1.pushNode 8 (UInt32.ofNat pIdx) 0 }
    else none

/-- Handle a parsed `meta` JSON object (`3.1.0` and `3.2.0` accepted, others DECLINE = `2`!). -/
def processExportMeta (st : ExportLoadState) (body : JVal) : ExportLoadState :=
  match body with
  | .jObj fs =>
    match jObjGet? fs kExporter, jObjGet? fs kFormat, jObjGet? fs kLean with
    | some (.jObj ef), some (.jObj ff), some (.jObj _) =>
      match jObjGet? ef kName, jObjGet? ff kVersion with
      | some (.jStr expName), some (.jStr fmtVer) =>
        if !eqBytesArr expName kLean4Exp then { st with status := arenaDecline }
        else if eqBytesArr fmtVer kVer310 || eqBytesArr fmtVer kVer320 then
          { st with hasMeta := true }
        else
          { st with status := arenaDecline }
      | _, _ => { st with status := arenaReject }
    | _, _, _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

def processExportNameObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  match jObjGet? fs kIn with
  | some (.jNat idx) =>
    if !Nat.beq idx st.names.size then { st with status := arenaReject }
    else match jObjGet? fs kStr, jObjGet? fs kNum with
      | some (.jObj sf), none =>
        match jObjGet? sf kPre, jObjGet? sf kStr with
        | some (.jNat pre), some (.jStr seg) =>
          if Nat.blt pre st.names.size then { st with names := st.names.pushStr pre seg }
          else { st with status := arenaReject }
        | _, _ => { st with status := arenaReject }
      | none, some (.jObj nf) =>
        match jObjGet? nf kPre, jObjGet? nf kI with
        | some (.jNat pre), some (.jNat nv) =>
          if Nat.blt pre st.names.size then { st with names := st.names.pushNum pre nv }
          else { st with status := arenaReject }
        | _, _ => { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

def processExportLevelObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  match jObjGet? fs kIl with
  | some (.jNat idx) =>
    if !Nat.beq idx st.levels.size then { st with status := arenaReject }
    else match jObjGet? fs kSucc, jObjGet? fs kMax, jObjGet? fs kIMax, jObjGet? fs kParam with
      | some (.jNat a), none, none, none =>
        if Nat.blt a st.levels.size then { st with levels := st.levels.push 1 (UInt32.ofNat a) 0 }
        else { st with status := arenaReject }
      | none, some (.jArr arr), none, none =>
        if !Nat.beq arr.size 2 then { st with status := arenaReject }
        else match arr.getD 0 .jNull, arr.getD 1 .jNull with
          | .jNat a, .jNat b =>
            if Nat.blt a st.levels.size && Nat.blt b st.levels.size then
              { st with levels := st.levels.push 2 (UInt32.ofNat a) (UInt32.ofNat b) }
            else { st with status := arenaReject }
          | _, _ => { st with status := arenaReject }
      | none, none, some (.jArr arr), none =>
        if !Nat.beq arr.size 2 then { st with status := arenaReject }
        else match arr.getD 0 .jNull, arr.getD 1 .jNull with
          | .jNat a, .jNat b =>
            if Nat.blt a st.levels.size && Nat.blt b st.levels.size then
              { st with levels := st.levels.push 3 (UInt32.ofNat a) (UInt32.ofNat b) }
            else { st with status := arenaReject }
          | _, _ => { st with status := arenaReject }
      | none, none, none, some (.jNat nm) =>
        if Nat.blt nm st.names.size then { st with levels := st.levels.push 4 (UInt32.ofNat nm) 0 }
        else { st with status := arenaReject }
      | _, _, _, _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

def processExportExprObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  match jObjGet? fs kIe with
  | some (.jNat idx) =>
    if !Nat.beq idx st.proofTbl.size then { st with status := arenaReject }
    else if let some (.jNat bv) := jObjGet? fs kBVar then
      { st with proofTbl := st.proofTbl.pushNode 0 (UInt32.ofNat bv) 0 }
    else if let some (.jNat u) := jObjGet? fs kSort then
      if Nat.blt u st.levels.size then { st with proofTbl := st.proofTbl.pushNode 1 (UInt32.ofNat u) 0 }
      else { st with status := arenaReject }
    else if let some (.jObj cf) := jObjGet? fs kConst then
      match jObjGet? cf kName, jObjGet? cf kUs with
      | some (.jNat nm), some (.jArr usArr) =>
        if !Nat.blt nm st.names.size then { st with status := arenaReject }
        else
          let (okU, us) := extractNatArrLoop usArr st.levels.size usArr.size 0 (emptyU32 usArr.size)
          if !okU then { st with status := arenaReject }
          else
            let lSt := st.proofTbl.lvlArgs.size
            let sl := packLvlSlice lSt us.size
            if isSentinel32 sl then { st with status := arenaDecline }
            else
              let pt1 := { st.proofTbl with lvlArgs := appendU32SliceLoop us us.size 0 st.proofTbl.lvlArgs }
              { st with proofTbl := pt1.pushNode 2 (UInt32.ofNat nm) sl }
      | _, _ => { st with status := arenaReject }
    else if let some (.jObj af) := jObjGet? fs kApp then
      match jObjGet? af kFn, jObjGet? af kArg with
      | some (.jNat f), some (.jNat a) =>
        if Nat.blt f st.proofTbl.size && Nat.blt a st.proofTbl.size then
          { st with proofTbl := st.proofTbl.pushNode 3 (UInt32.ofNat f) (UInt32.ofNat a) }
        else { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
    else if let some (.jObj lf) := jObjGet? fs kLam then
      match jObjGet? lf kType, jObjGet? lf kBody, jObjGet? lf kBinderInfo with
      | some (.jNat ty), some (.jNat bd), some (.jStr _) =>
        if Nat.blt ty st.proofTbl.size && Nat.blt bd st.proofTbl.size then
          { st with proofTbl := st.proofTbl.pushNode 4 (UInt32.ofNat ty) (UInt32.ofNat bd) }
        else { st with status := arenaReject }
      | _, _, _ => { st with status := arenaReject }
    else if let some (.jObj ff) := jObjGet? fs kForallE then
      match jObjGet? ff kType, jObjGet? ff kBody, jObjGet? ff kBinderInfo with
      | some (.jNat ty), some (.jNat bd), some (.jStr _) =>
        if Nat.blt ty st.proofTbl.size && Nat.blt bd st.proofTbl.size then
          { st with proofTbl := st.proofTbl.pushNode 5 (UInt32.ofNat ty) (UInt32.ofNat bd) }
        else { st with status := arenaReject }
      | _, _, _ => { st with status := arenaReject }
    else if let some (.jObj ef) := jObjGet? fs kLetE then
      match jObjGet? ef kType, jObjGet? ef kValue, jObjGet? ef kBody, jObjGet? ef kNondep with
      | some (.jNat ty), some (.jNat vl), some (.jNat bd), some (.jBool _) =>
        if Nat.blt ty st.proofTbl.size && Nat.blt vl st.proofTbl.size && Nat.blt bd st.proofTbl.size then
          let exIdx := st.proofTbl.extra0.size
          let pt1 := { st.proofTbl with
            extra0 := st.proofTbl.extra0.push (UInt32.ofNat vl)
            extra1 := st.proofTbl.extra1.push (UInt32.ofNat bd) }
          { st with proofTbl := pt1.pushNode 6 (UInt32.ofNat ty) (UInt32.ofNat exIdx) }
        else { st with status := arenaReject }
      | _, _, _, _ => { st with status := arenaReject }
    else if let some (.jObj pf) := jObjGet? fs kProj then
      match jObjGet? pf kTypeName, jObjGet? pf kIdx, jObjGet? pf kStruct with
      | some (.jNat tnm), some (.jNat fIdx), some (.jNat sub) =>
        if Nat.blt tnm st.names.size && Nat.blt sub st.proofTbl.size then
          let exIdx := st.proofTbl.extra0.size
          let pt1 := { st.proofTbl with
            extra0 := st.proofTbl.extra0.push (UInt32.ofNat sub)
            extra1 := st.proofTbl.extra1.push (UInt32.ofNat tnm) }
          { st with proofTbl := pt1.pushNode 7 (UInt32.ofNat fIdx) (UInt32.ofNat exIdx) }
        else { st with status := arenaReject }
      | _, _, _ => { st with status := arenaReject }
    else if let some (.jStr ns) := jObjGet? fs kNatVal then
      let (okN, v, pEnd) := parseJsonNat ns ns.size 0 38654705
      if !okN || !Nat.beq pEnd ns.size then { st with status := arenaReject }
      else
        let pIdx := st.proofTbl.natPool.size
        let pt1 := { st.proofTbl with natPool := st.proofTbl.natPool.push v }
        { st with proofTbl := pt1.pushNode 8 (UInt32.ofNat pIdx) 0 }
    else if let some (.jStr sb) := jObjGet? fs kStrVal then
      let sIdx := st.proofTbl.strOff.size
      let sOff := st.proofTbl.strBytes.size
      let pt1 := { st.proofTbl with
        strOff   := st.proofTbl.strOff.push (UInt32.ofNat sOff)
        strLen   := st.proofTbl.strLen.push (UInt32.ofNat sb.size)
        strBytes := appendU8ArrLoop sb sb.size 0 st.proofTbl.strBytes }
      { st with proofTbl := pt1.pushNode 9 (UInt32.ofNat sIdx) 0 }
    else if let some (.jObj mf) := jObjGet? fs kMData then
      match jObjGet? mf kExpr with
      | some (.jNat sub) =>
        if Nat.blt sub st.proofTbl.size then
          { st with proofTbl := st.proofTbl.pushNode 10 (UInt32.ofNat sub) 0 }
        else { st with status := arenaReject }
      | _ => { st with status := arenaReject }
    else { st with status := arenaReject }
  | _ => { st with status := arenaReject }

/-- Allocate a fresh `ConstId` for `nameIdx`, rejecting duplicate declarations (`arenaReject = 1`). -/
def assignConstId (st : ExportLoadState) (nameIdx : Nat) : Bool × ExportLoadState × ConstId :=
  if !Nat.blt nameIdx st.names.size then (false, { st with status := arenaReject }, notFound32)
  else if st.names.assigned.getD nameIdx notFound32 != notFound32 then
    -- Duplicate declaration of the same name → REJECT!
    (false, { st with status := arenaReject }, notFound32)
  else
    let pin := st.names.pinnedCid.getD nameIdx notFound32
    if pin == cidSorryAxMarker then
      (true, st, cidSorryAxMarker)
    else if pin != notFound32 then
      -- Only assign pinned slot if not already taken
      if cmetaKind (st.env.consts.meta0At pin) != ckindEmpty then
        (false, { st with status := arenaReject }, notFound32)
      else
        let nms' := { st.names with assigned := st.names.assigned.setIfInBounds nameIdx pin }
        (true, { st with names := nms' }, pin)
    else
      let cid := st.nextUserCid
      let nms' := { st.names with assigned := st.names.assigned.setIfInBounds nameIdx cid }
      (true, { st with names := nms', nextUserCid := cid + (1 : UInt32) }, cid)

def parseHintVal : JVal → Bool × UInt32 × UInt32
  | .jStr bs =>
    if eqBytesArr bs kOpaque then (true, hintOpaque, 0)
    else if eqBytesArr bs kAbbrev then (true, hintAbbrev, 0)
    else (false, 0, 0)
  | .jObj fs =>
    match jObjGet? fs kRegular with
    | some (.jNat h) => (Nat.blt h 0x100000000, hintRegular, UInt32.ofNat h)
    | _ => (false, 0, 0)
  | _ => (false, 0, 0)

def processExportDecl (st : ExportLoadState) (tag : Array UInt8) (body : JVal) : ExportLoadState :=
  match body with
  | .jObj fs =>
    if eqBytesArr tag kDef then
      match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
            jObjGet? fs kValue, jObjGet? fs kHints, jObjGet? fs kSafety with
      | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jNat valE),
        some hVal, some (.jStr saf) =>
        if !eqBytesArr saf kSafe then { st with status := arenaDecline }
        else
          let (okH, hKind, hHeight) := parseHintVal hVal
          let (okL, lps) := extractNatArrLoop lpsArr st.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
          if !okH || !okL || !Nat.blt tyE st.proofTbl.size || !Nat.blt valE st.proofTbl.size then
            { st with status := arenaReject }
          else
            let (okId, st1, cid) := assignConstId st nm
            if !okId || cid == cidSorryAxMarker then { st1 with status := arenaReject }
            else
              let (okT, env1, tyId, dm1) :=
                matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 tyE st1.env 0
              if !okT then { st1 with status := arenaReject }
              else
                let (okV, env2, valId, dm2) :=
                  matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 valE env1 dm1
                if !okV then { st1 with status := arenaReject }
                else
                  let ng := st1.names.nsGroup.getD nm 1
                  let lim := st1.declSeq
                  let myKey := computeSchedKey lim ng dm2
                  let key := st1.names.keyOfName nm cid
                  let env3 := installConstWithMasks env2 cid key ckindDefn hKind true
                    (UInt32.ofNat lps.size) tyId valId hHeight 0 lim myKey st1.curCaps
                  let lOff := st1.taskLpsPool.size
                  let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                  let tFlags := taskFlagIsDefn ||| taskFlagSrcExport
                  let tasks' := env3.tasks.pushTask cid lim st1.curCaps tFlags
                    (UInt32.ofNat valE) (UInt32.ofNat tyE)
                  { st1 with
                    declSeq     := lim + (1 : UInt32)
                    env         := { env3 with tasks := tasks' }
                    taskNs      := st1.taskNs.push ng
                    taskLpsOff  := st1.taskLpsOff.push (UInt32.ofNat lOff)
                    taskLpsLen  := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                    taskLpsPool := lPool' }
      | _, _, _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kThm then
      -- `.thm`: materialize ONLY `type` into `EnvExprSoA`, leave `value` lazy in `ProofExportTable`!
      match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kValue with
      | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jNat valE) =>
        let (okL, lps) := extractNatArrLoop lpsArr st.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
        if !okL || !Nat.blt tyE st.proofTbl.size || !Nat.blt valE st.proofTbl.size then
          { st with status := arenaReject }
        else
          let (okId, st1, cid) := assignConstId st nm
          if !okId || cid == cidSorryAxMarker then { st1 with status := arenaReject }
          else
            let (okT, env1, tyId, dm1) :=
              matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 tyE st1.env 0
            if !okT then { st1 with status := arenaReject }
            else
              let ng := st1.names.nsGroup.getD nm 1
              let lim := st1.declSeq
              let myKey := computeSchedKey lim ng dm1
              let key := st1.names.keyOfName nm cid
              -- `valOrOff = nullHandle` enforced by `installConstWithMasks`!
              let env2 := installConstWithMasks env1 cid key ckindThm hintOpaque false
                (UInt32.ofNat lps.size) tyId nullHandle 0 0 lim myKey st1.curCaps
              let lOff := st1.taskLpsPool.size
              let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
              let tFlags := taskFlagIsThm ||| taskFlagSrcExport
              let tasks' := env2.tasks.pushTask cid lim st1.curCaps tFlags
                (UInt32.ofNat valE) (UInt32.ofNat tyE)
              { st1 with
                declSeq     := lim + (1 : UInt32)
                env         := { env2 with tasks := tasks' }
                taskNs      := st1.taskNs.push ng
                taskLpsOff  := st1.taskLpsOff.push (UInt32.ofNat lOff)
                taskLpsLen  := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                taskLpsPool := lPool' }
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kOpaque then
      match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
            jObjGet? fs kValue, jObjGet? fs kIsUnsafe with
      | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jNat valE), some (.jBool isUns) =>
        if isUns then { st with status := arenaDecline }
        else
          let (okL, lps) := extractNatArrLoop lpsArr st.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
          if !okL || !Nat.blt tyE st.proofTbl.size || !Nat.blt valE st.proofTbl.size then
            { st with status := arenaReject }
          else
            let (okId, st1, cid) := assignConstId st nm
            if !okId || cid == cidSorryAxMarker then { st1 with status := arenaReject }
            else
              let (okT, env1, tyId, dm1) :=
                matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 tyE st1.env 0
              if !okT then { st1 with status := arenaReject }
              else
                let ng := st1.names.nsGroup.getD nm 1
                let lim := st1.declSeq
                let myKey := computeSchedKey lim ng dm1
                let key := st1.names.keyOfName nm cid
                let env2 := installConstWithMasks env1 cid key ckindOpaque hintOpaque false
                  (UInt32.ofNat lps.size) tyId nullHandle 0 0 lim myKey st1.curCaps
                let lOff := st1.taskLpsPool.size
                let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                let tFlags := taskFlagIsOpaque ||| taskFlagSrcExport
                let tasks' := env2.tasks.pushTask cid lim st1.curCaps tFlags
                  (UInt32.ofNat valE) (UInt32.ofNat tyE)
                { st1 with
                  declSeq     := lim + (1 : UInt32)
                  env         := { env2 with tasks := tasks' }
                  taskNs      := st1.taskNs.push ng
                  taskLpsOff  := st1.taskLpsOff.push (UInt32.ofNat lOff)
                  taskLpsLen  := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                  taskLpsPool := lPool' }
      | _, _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kAxiom then
      match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kIsUnsafe with
      | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jBool isUns) =>
        if isUns then { st with status := arenaDecline }
        else
          let (okL, lps) := extractNatArrLoop lpsArr st.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
          if !okL || !Nat.blt tyE st.proofTbl.size then { st with status := arenaReject }
          else
            let pin := st.names.pinnedCid.getD nm notFound32
            if pin == cidSorryAxMarker then
              -- Tolerate `sorryAx` declaration without installing it!
              st
            else
              let isStdAx := pin == cidPropext || pin == cidChoice || pin == cidQuotSound
              if !isStdAx && !st.allowAxioms then { st with status := arenaDecline }
              else
                let (okId, st1, cid) := assignConstId st nm
                if !okId then st1
                else
                  let (okT, env1, tyId, dm1) :=
                    matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 tyE st1.env 0
                  if !okT then { st1 with status := arenaReject }
                  else
                    let ng := st1.names.nsGroup.getD nm 1
                    let lim := st1.declSeq
                    let myKey := computeSchedKey lim ng dm1
                    let key := st1.names.keyOfName nm cid
                    let env2 := installConstWithMasks env1 cid key ckindAxiom hintOpaque false
                      (UInt32.ofNat lps.size) tyId nullHandle 0 0 lim myKey st1.curCaps
                    let lOff := st1.taskLpsPool.size
                    let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                    let tFlags := taskFlagNeedsFallback ||| taskFlagSrcExport
                    let tasks' := env2.tasks.pushTask cid lim st1.curCaps tFlags
                      notFound32 (UInt32.ofNat tyE)
                    { st1 with
                      declSeq     := lim + (1 : UInt32)
                      env         := { env2 with tasks := tasks' }
                      taskNs      := st1.taskNs.push ng
                      taskLpsOff  := st1.taskLpsOff.push (UInt32.ofNat lOff)
                      taskLpsLen  := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                      taskLpsPool := lPool' }
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kQuot then
      match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kKind with
      | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jStr _) =>
        let (okL, lps) := extractNatArrLoop lpsArr st.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
        if !okL || !Nat.blt tyE st.proofTbl.size then { st with status := arenaReject }
        else
          let (okId, st1, cid) := assignConstId st nm
          if !okId then st1
          else
            let (okT, env1, tyId, dm1) :=
              matExportExprToEnv st1.names st1.levels st1.proofTbl lps 4096 tyE st1.env 0
            if !okT then { st1 with status := arenaReject }
            else
              let ng := st1.names.nsGroup.getD nm 1
              let lim := st1.declSeq
              let myKey := computeSchedKey lim ng dm1
              let key := st1.names.keyOfName nm cid
              let env2 := installConstWithMasks env1 cid key ckindAxiom hintOpaque false
                (UInt32.ofNat lps.size) tyId nullHandle 0 0 lim myKey st1.curCaps
              let lOff := st1.taskLpsPool.size
              let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
              let tFlags := taskFlagNeedsFallback ||| taskFlagSrcExport
              let tasks' := env2.tasks.pushTask cid lim st1.curCaps tFlags
                notFound32 (UInt32.ofNat tyE)
              { st1 with
                declSeq     := lim + (1 : UInt32)
                env         := { env2 with tasks := tasks' }
                taskNs      := st1.taskNs.push ng
                taskLpsOff  := st1.taskLpsOff.push (UInt32.ofNat lOff)
                taskLpsLen  := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                taskLpsPool := lPool' }
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kInductive then
      match jObjGet? fs kTypes, jObjGet? fs kCtors, jObjGet? fs kRecs with
      | some (.jArr tys), some (.jArr ctors), some (.jArr recs) =>
        -- Install type formers, constructors, and recursors with `taskFlagNeedsFallback`
        -- (anti-spoofing: `curCaps` is NOT blindly bumped here!)
        let installGroup := fun (ck : UInt32) (arr : Array JVal) (s0 : ExportLoadState) =>
          let rec go : Nat → Nat → ExportLoadState → ExportLoadState
            | 0, _, s => s
            | r + 1, i, s =>
              if s.status != arenaAccept || Nat.ble arr.size i then s
              else match arr.getD i .jNull with
                | .jObj cfs =>
                  match jObjGet? cfs kName, jObjGet? cfs kLevelParams,
                        jObjGet? cfs kType, jObjGet? cfs kIsUnsafe with
                  | some (.jNat nm), some (.jArr lpsArr), some (.jNat tyE), some (.jBool isUns) =>
                    if isUns then { s with status := arenaDecline }
                    else
                      let (okL, lps) := extractNatArrLoop lpsArr s.names.size lpsArr.size 0 (emptyU32 lpsArr.size)
                      if !okL || !Nat.blt tyE s.proofTbl.size then { s with status := arenaReject }
                      else
                        let (okId, s1, cid) := assignConstId s nm
                        if !okId then s1
                        else
                          let (okT, env1, tyId, dm1) :=
                            matExportExprToEnv s1.names s1.levels s1.proofTbl lps 4096 tyE s1.env 0
                          if !okT then { s1 with status := arenaReject }
                          else
                            let ng := s1.names.nsGroup.getD nm 1
                            let lim := s1.declSeq
                            let myKey := computeSchedKey lim ng dm1
                            let key := s1.names.keyOfName nm cid
                            let aux0 :=
                              if ck == ckindCtor then
                                let nP := match jObjGet? cfs kNumParams with | some (.jNat x) => UInt32.ofNat x | _ => 0
                                let nF := match jObjGet? cfs kNumFields with | some (.jNat x) => UInt32.ofNat x | _ => 0
                                packHiLo16 nP nF
                              else 0
                            let aux1 :=
                              if ck == ckindCtor then
                                match jObjGet? cfs kInduct with
                                | some (.jNat inNm) => s1.names.assigned.getD inNm 0
                                | _ => 0
                              else 0
                            let env2 := installConstWithMasks env1 cid key ck hintOpaque false
                              (UInt32.ofNat lps.size) tyId nullHandle aux0 aux1 lim myKey s1.curCaps
                            let lOff := s1.taskLpsPool.size
                            let lPool' := appendU32SliceLoop lps lps.size 0 s1.taskLpsPool
                            let tFlags := taskFlagNeedsFallback ||| taskFlagSrcExport
                            let tasks' := env2.tasks.pushTask cid lim s1.curCaps tFlags
                              notFound32 (UInt32.ofNat tyE)
                            go r (i + 1)
                              { s1 with
                                declSeq     := lim + (1 : UInt32)
                                env         := { env2 with tasks := tasks' }
                                taskNs      := s1.taskNs.push ng
                                taskLpsOff  := s1.taskLpsOff.push (UInt32.ofNat lOff)
                                taskLpsLen  := s1.taskLpsLen.push (UInt32.ofNat lps.size)
                                taskLpsPool := lPool' }
                  | _, _, _, _ => { s with status := arenaReject }
                | _ => { s with status := arenaReject }
          go arr.size 0 s0
        let st1 := installGroup ckindInd tys st
        let st2 := installGroup ckindCtor ctors st1
        installGroup ckindRec recs st2
      | _, _, _ => { st with status := arenaReject }
    else { st with status := arenaReject }
  | _ => { st with status := arenaReject }

/-- Process one non-empty NDJSON line `bs[lineStart .. lineEnd)`: tries the zero-alloc
canonical byte-template fast path first, falling back to `parseJsonLineExact`. -/
def processExportLine (st : ExportLoadState) (bs : Array UInt8) (lineStart lineEnd : Nat) :
    ExportLoadState :=
  if st.status != arenaAccept then st
  else
    let s := skipWs bs lineEnd lineStart
    if Nat.ble lineEnd s then st
    else if st.hasMeta then
      -- Canonical fast path on `{"in":`, `{"il":`, `{"ie":`!
      match tryFastNameLine st bs s lineEnd with
      | some st' => st'
      | none =>
        match tryFastLevelLine st bs s lineEnd with
        | some st' => st'
        | none =>
          match tryFastExprLine st bs s lineEnd with
          | some st' => st'
          | none =>
            let (okJ, jv) := parseJsonLineExact bs s lineEnd
            if !okJ then { st with status := arenaReject }
            else match jv with
              | .jObj fs =>
                if (jObjGet? fs kIn).isSome then processExportNameObj st fs
                else if (jObjGet? fs kIl).isSome then processExportLevelObj st fs
                else if (jObjGet? fs kIe).isSome then processExportExprObj st fs
                else if Nat.beq fs.size 1 then
                  let (tag, body) := fs.getD 0 (emptyU8 0, .jNull)
                  if eqBytesArr tag kMeta then { st with status := arenaReject }
                  else processExportDecl st tag body
                else { st with status := arenaReject }
              | _ => { st with status := arenaReject }
    else
      -- First non-empty record MUST be `meta`!
      let (okJ, jv) := parseJsonLineExact bs s lineEnd
      if !okJ then { st with status := arenaReject }
      else match jv with
        | .jObj fs =>
          if Nat.beq fs.size 1 then
            let (tag, body) := fs.getD 0 (emptyU8 0, .jNull)
            if eqBytesArr tag kMeta then processExportMeta st body
            else { st with status := arenaReject }
          else { st with status := arenaReject }
        | _ => { st with status := arenaReject }

def scanLineEndLoop (bs : Array UInt8) (endPos : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then pos
    else if bs.getD pos (0 : UInt8) == (0x0A : UInt8) then pos
    else scanLineEndLoop bs endPos rem (pos + 1)

def loadExportLinesLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → ExportLoadState → ExportLoadState
  | 0, _, st => st
  | rem + 1, pos, st =>
    if st.status != arenaAccept || Nat.ble endPos pos then st
    else
      let le := scanLineEndLoop bs endPos (endPos - pos) pos
      let leTrim :=
        if Nat.blt pos le && bs.getD (le - 1) (0 : UInt8) == (0x0D : UInt8) then le - 1 else le
      let st1 := processExportLine st bs pos leTrim
      let nextPos := if Nat.blt le endPos then le + 1 else endPos
      loadExportLinesLoop bs endPos rem nextPos st1

/-- Top-level `lean4export` `3.1.0`/`3.2.0` NDJSON Phase-A loader.
Returns `ExportLoadState` with `status ∈ {0=ACCEPT, 1=REJECT, 2=DECLINE}` and
namespace-scheduled `env.tasks` (`Order.scheduleEnvTasks`). -/
def loadExportBytes (bs : Array UInt8) (allowAxioms : Bool := false) : ExportLoadState :=
  let st0 : ExportLoadState := { allowAxioms }
  let st1 := loadExportLinesLoop bs bs.size (bs.size + 1) 0 st0
  if st1.status != arenaAccept then st1
  else if !st1.hasMeta then { st1 with status := arenaReject }
  else
    let (env2, perm) := scheduleEnvTasks st1.env st1.taskNs orderChunkSize
    { st1 with env := env2, perm }

/-- Phase-B lazy `.thm`/`.opaq` proof decoder for NDJSON tasks: decodes `valExportId`
directly from `st.proofTbl` into worker-local `ScratchExprSoA` (`bit 29 = 1`). -/
def decodeExportTaskProofToScratch (st : ExportLoadState) (origTaskIdx : Nat)
    (valExportId : UInt32) (a : ConIxArena) (epoch : UInt32) : Bool × ConIxArena × ExprId :=
  if valExportId == notFound32 then (false, a, nullHandle)
  else
    let lOff := (st.taskLpsOff.getD origTaskIdx 0).toNat
    let lLen := (st.taskLpsLen.getD origTaskIdx 0).toNat
    let rec gatherLps : Nat → Nat → Array UInt32 → Array UInt32
      | 0, _, acc => acc
      | r + 1, j, acc => gatherLps r (j + 1) (acc.push (st.taskLpsPool.getD (lOff + j) 0))
    let lps := gatherLps lLen 0 (emptyU32 lLen)
    matExportExprToScratch st.names st.levels st.proofTbl lps epoch 4096 valExportId.toNat a

end Ix.ConIx

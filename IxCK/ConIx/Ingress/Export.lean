module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Order
public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.Kernel.Checker.Native
public import IxCK.Kernel.Checker.Utf8Nat

@[expose] public section

/-!
# Fast Verified `lean4export` `3.1.0`/`3.2.0` NDJSON Reader (`IxCK.ConIx.Ingress.Export`)

Track 2 Ingress Path 2A of `ConIx-KHM` (`con-ix-06-design.md` §3.1):
* **Dual-layer line parser (zero `String` literals, zero `Std.HashMap`, zero `USize`):**
  1. **Canonical fast-path byte-template matcher** directly over raw UTF-8 line slices
     (`{"in":…}`, `{"il":…}`, `{"ie":…}`) with zero AST allocation.
  2. **Total verified recursive-descent JSON fallback (`JVal` + `parseJsonVal`)** handling
     arbitrary whitespace, reordered object keys, escaped strings (`\"`, `\\`, `\n`, `\t`,
     `\uXXXX`), `meta`, `mdata`, `axiom`, `opaque`, `quot`, and `inductive` blocks.
* **Sparse / non-contiguous export IDs + canonical `Name` deduplication (`ExportIdMap`):**
  - Dense O(1) prefix array + `EnvHashMap64` sparse overflow supports gaps and out-of-order
    export IDs (`{"in":99,…}`, `{"il":…}`, `{"ie":…}`) with zero OOM on huge IDs and strict
    duplicate-rebind rejection.
  - Canonical `(parentCanon, kind, seg/num)` interning maps distinct export IDs spelling the
    same Lean `Name` to the exact same canonical slot and `Key .anon`.
* **O(DAG) memoized lazy `ProofExportTable` + verified `IxCK.Kernel.Checker.Native` Phase A:**
  - `.thm` and `.opaq` proof bodies stay out of `PhaseA` `EnvExprSoA` (materialized lazily in
    Phase B directly into worker-local `ScratchExprSoA` or DAG-shared `HExpr .anon`).
  - **ALL** `inductive` blocks, `quot` records, basis blocks (`Eq`, `Nat`, `PUnit`, `Empty`,
    `False`, `Quot`), standard axioms (`propext`, `Classical.choice`, `Quot.sound`), compiler-trust
    declarations, `sorryAx`, and structural `Nat` operations are validated synchronously in Phase A
    via verified `IxCK.Kernel.Checker.Native` (`hIndShapeOkC`, `basisPinHitFO`, `indParamsOkFO`,
    `blockParts?FO`, `checkBlockWithTrie`, `quotPinHitFO`, `hStdAxiomOk`, `certifyNatEqsCached`),
    mirroring certified `RecRuleSoA`, `ProjTableSoA`, `IndCaps`, and monotone `curCaps` into
    `ConIxEnv` in exact 1-to-1 slot lockstep with `FinalHEnv`!
* **Exact Lean Kernel Arena Exit Codes (`0` ACCEPT, `1` REJECT, `2` DECLINE):**
  - Enforces `meta` first & once, accepts any non-empty `exporter.name` (e.g. `"lean4export"`,
    `"con-leche-prelude"`), gating strictly on `format.version ∈ {"3.1.0", "3.2.0"}` when
    `format` is present (else `DECLINE = 2`).
  - Declines (`2`) on `unsafe`/`partial` declarations, non-standard axioms (unless `allowAxioms`),
    unrecognized quotient / standard-axiom shapes, and any *use* of tolerated inert declarations
    (`sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.reduceBool`,
    `Lean.reduceNat`).
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role Level LevelParam Expr HExpr ConstantVal ConstantInfo
  HConstantVal HConstInfo HRecRule HRecRuleFire RecRule IndCaps ReducibilityHint
  Declaration QuotKind BasisKind Evidences Evidence
  FinalHEnv FinalTrie KeyTrie CheckCache LiftCache UnliftCache DualArena CachedCheckState Env
  BlockParts BlockShape MemberShape RecShape TargetMajor NestFieldKind ClassRead
  checkConstantValCached checkBlockWithTrie hIndShapeOkC basisPinHitFO quotPinHitFO
  indParamsOkFO blockParts?FO hAddedNoBackAux seqInstallList seqInstallBasis
  hAddedRecCtorsOk hStdAxiomOk quotSoundAxiomCanonEqFO hConstsResolveAtC
  annotateCached inferCached ensureSortCached isDefEqCached hAllLevelParamsDefined
  hThmFastAnnot? exprThmFastAnnot hLiftExprIC hUnliftIfChanged hLiftConstInfoMemo
  declAnchorOkFO anchorMismatch?FO keyIsCompilerTrustFO keyIsCompilerTrustAxiomFO
  keyIsCompilerTrustOpaqueFO keyIsTrustCompilerFO natListNodupFO natOpNames natDivModNames
  natOpEquationsFO natOpDepsFO hNatOpGuard hAllNatOpStoredOk substNatOpEqs
  hAllNatOpEqsResolveAt certifyNatEqsCached hOptIsEqA projTableName reservedBasisNames
  keyIsProjFnShapeFO keyListContainsFO keyEqArr hRecRulesIsK
  propextName choiceName sorryAxName quotSoundName eqName quotName andName
  boolTrueName boolFalseName utf8DecodeNatBytes
  blockMemberNamesFO blockAllCtorsFO mapCtorNames keysNodupFO blockRawRecFO blockLpsFO
  classReadIdx checkBlockIndsFast overlayListChrono checkBlockCtorsFast blockNestCtxFO
  checkBlockClassesFast checkBlockPositivityFast nestSeedsFO classSeedsFO
  checkBlockIdxSortsFast consBlockCtors genRecCheckFast blockNestedBitFO
  streamRecsCheckFast consBlockRecsTIdx checkBlockTablesTrie indexedFind?
  blockElimOnlyAtZeroFO)

local instance (priority := high) instBEqU8Export : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Export : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Export : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatExport : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolExport : BEq Bool := ⟨beqBool⟩

/-! ## Exact Lean Kernel Arena Verdict Codes -/

def arenaAccept  : UInt32 := 0
def arenaReject  : UInt32 := 1
def arenaDecline : UInt32 := 2

/-- Sentinel Phase-B task flag: earlier tasks in stream order run first, then this final task
surfaces a deferred Phase-A semantic `DECLINE` (`exit 2`) if all earlier tasks accepted! -/
def taskFlagPhaseADecline : UInt32 := 0x00001000

def exportPhaseAFuel : Nat := 10000000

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

/-- Exact packed ≤16-byte ASCII key (`len`, `w0`, `w1`, `w2`, `w3` LE `UInt32` words).
Replaces heap-allocated `Array UInt8` key CAFs with 5 scalar words for compact ANF. -/
structure AsciiKey where
  len : UInt32
  w0  : UInt32
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  deriving Inhabited

def matchKeyLoop (bs : Array UInt8) (k : AsciiKey) (off : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let wi := i >>> 2
    let w := if Nat.beq wi 0 then k.w0 else if Nat.beq wi 1 then k.w1 else if Nat.beq wi 2 then k.w2 else k.w3
    let sh := UInt32.ofNat ((i &&& 3) * 8)
    let exp := ((w >>> sh) &&& (0xFF : UInt32)).toUInt8
    if bs.getD (off + i) (0 : UInt8) != exp then false
    else matchKeyLoop bs k off rem (i + 1)

def matchKeyAtGo (bs : Array UInt8) (k : AsciiKey) (endPos off : Nat) : Nat → Bool
  | 0 =>
    let n := k.len.toNat
    Nat.ble (off + n) endPos && matchKeyLoop bs k off n 0
  | r + 1 => matchKeyAtGo bs k endPos off r

@[inline] def matchKeyAt (bs : Array UInt8) (k : AsciiKey) (endPos off : Nat) : Bool :=
  matchKeyAtGo bs k endPos off 0

def eqSliceKeyGo (bs : Array UInt8) (off len : Nat) (k : AsciiKey) : Nat → Bool
  | 0 =>
    let n := k.len.toNat
    Nat.beq len n && matchKeyLoop bs k off n 0
  | r + 1 => eqSliceKeyGo bs off len k r

@[inline] def eqSliceKey (bs : Array UInt8) (off len : Nat) (k : AsciiKey) : Bool :=
  eqSliceKeyGo bs off len k 0

def eqBytesKeyGo (bs : Array UInt8) (k : AsciiKey) : Nat → Bool
  | 0 =>
    let n := k.len.toNat
    Nat.beq bs.size n && matchKeyLoop bs k 0 n 0
  | r + 1 => eqBytesKeyGo bs k r

@[inline] def eqBytesKey (bs : Array UInt8) (k : AsciiKey) : Bool :=
  eqBytesKeyGo bs k 0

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

def parseJsonNatGo (bs : Array UInt8) (endPos pos maxDigits : Nat) : Nat → Bool × Nat × Nat
  | 0 =>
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
  | r + 1 => parseJsonNatGo bs endPos pos maxDigits r

@[inline] def parseJsonNat (bs : Array UInt8) (endPos pos : Nat) (maxDigits : Nat := 32) :
    Bool × Nat × Nat :=
  parseJsonNatGo bs endPos pos maxDigits 0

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

/-- Strict UTF-8 validation over raw slice `bs[pos .. endPos)` (rejects lone/invalid bytes,
overlong encodings, UTF-8 encoded surrogates `U+D800..U+DFFF`, and codepoints `> U+10FFFF`). -/
def isValidUtf8SliceLoop (bs : Array UInt8) (endPos : Nat) : Nat → Nat → Bool
  | 0, pos => Nat.ble endPos pos
  | rem + 1, pos =>
    if Nat.ble endPos pos then true
    else
      let b0 := (bs.getD pos 0).toNat
      if Nat.blt b0 0x80 then
        isValidUtf8SliceLoop bs endPos rem (pos + 1)
      else if Nat.ble 0xC2 b0 && Nat.ble b0 0xDF then
        if !Nat.blt (pos + 1) endPos then false
        else
          let b1 := (bs.getD (pos + 1) 0).toNat
          if Nat.ble 0x80 b1 && Nat.ble b1 0xBF then
            isValidUtf8SliceLoop bs endPos rem (pos + 2)
          else false
      else if Nat.ble 0xE0 b0 && Nat.ble b0 0xEF then
        if !Nat.blt (pos + 2) endPos then false
        else
          let b1 := (bs.getD (pos + 1) 0).toNat
          let b2 := (bs.getD (pos + 2) 0).toNat
          let b1Ok :=
            if Nat.beq b0 0xE0 then Nat.ble 0xA0 b1 && Nat.ble b1 0xBF
            else if Nat.beq b0 0xED then Nat.ble 0x80 b1 && Nat.ble b1 0x9F
            else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
          if b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF then
            isValidUtf8SliceLoop bs endPos rem (pos + 3)
          else false
      else if Nat.ble 0xF0 b0 && Nat.ble b0 0xF4 then
        if !Nat.blt (pos + 3) endPos then false
        else
          let b1 := (bs.getD (pos + 1) 0).toNat
          let b2 := (bs.getD (pos + 2) 0).toNat
          let b3 := (bs.getD (pos + 3) 0).toNat
          let b1Ok :=
            if Nat.beq b0 0xF0 then Nat.ble 0x90 b1 && Nat.ble b1 0xBF
            else if Nat.beq b0 0xF4 then Nat.ble 0x80 b1 && Nat.ble b1 0x8F
            else Nat.ble 0x80 b1 && Nat.ble b1 0xBF
          if b1Ok && Nat.ble 0x80 b2 && Nat.ble b2 0xBF &&
             Nat.ble 0x80 b3 && Nat.ble b3 0xBF then
            isValidUtf8SliceLoop bs endPos rem (pos + 4)
          else false
      else false

/-- Fast unescaped JSON string scan: returns `(ok, startOff, byteLen, nextPos)` if
`bs[pos..)` is `"..."` with NO backslash escapes, NO control chars `< 0x20`, and valid UTF-8. -/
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
    if !ok then (false, 0, 0, s1)
    else if !isValidUtf8SliceLoop bs s1 (s1 - s0) s0 then (false, 0, 0, s1)
    else (true, s0, s1 - s0, s1 + 1)

/-! ## Total Verified Recursive-Descent JSON Fallback Parser (`JVal`) -/

inductive JVal where
  | jNull
  | jBool (b : Bool)
  | jNat (n : Nat)
  | jNeg (mag : Nat)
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

def parseJsonHex4 (bs : Array UInt8) (pos : Nat) : UInt32 :=
  let h0 := hexNibble (bs.getD pos 0)
  let h1 := hexNibble (bs.getD (pos + 1) 0)
  let h2 := hexNibble (bs.getD (pos + 2) 0)
  let h3 := hexNibble (bs.getD (pos + 3) 0)
  if h0 == notFound32 || h1 == notFound32 || h2 == notFound32 || h3 == notFound32 then
    notFound32
  else
    (h0 <<< (12 : UInt32)) ||| (h1 <<< (8 : UInt32)) ||| (h2 <<< (4 : UInt32)) ||| h3

def parseJsonStrEscStep (bs : Array UInt8) (endPos pos : Nat) (acc : Array UInt8) :
    Bool × Array UInt8 × Nat :=
  if Nat.ble endPos (pos + 1) then (false, acc, pos)
  else
    let e := bs.getD (pos + 1) (0 : UInt8)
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
        let cp32 := parseJsonHex4 bs (pos + 2)
        if cp32 == notFound32 then (false, acc, pos)
        else
          let cp := cp32.toNat
          if Nat.ble 0xD800 cp && Nat.ble cp 0xDBFF then
            if Nat.ble (pos + 12) endPos &&
               bs.getD (pos + 6) 0 == (0x5C : UInt8) &&
               bs.getD (pos + 7) 0 == (0x75 : UInt8) then
              let lo32 := parseJsonHex4 bs (pos + 8)
              if lo32 == notFound32 then (false, acc, pos)
              else
                let lo := lo32.toNat
                if Nat.ble 0xDC00 lo && Nat.ble lo 0xDFFF then
                  let fullCp := 0x10000 + ((cp - 0xD800) <<< 10) + (lo - 0xDC00)
                  (true, pushUtf8Codepoint acc fullCp, pos + 12)
                else (false, acc, pos)
            else (false, acc, pos)
          else if Nat.ble 0xDC00 cp && Nat.ble cp 0xDFFF then
            (false, acc, pos)
          else (true, pushUtf8Codepoint acc cp, pos + 6)
    else (false, acc, pos)

def parseJsonStrFullLoop (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Nat → Array UInt8 → Bool × Array UInt8 × Nat
  | 0, _, pos, acc => (false, acc, pos)
  | rem + 1, runStart, pos, acc =>
    if Nat.ble endPos pos then (false, acc, pos)
    else
      let b := bs.getD pos (0 : UInt8)
      if b == (0x22 : UInt8) then
        if isValidUtf8SliceLoop bs pos (pos - runStart) runStart then (true, acc, pos + 1)
        else (false, acc, pos)
      else if Nat.blt b.toNat 0x20 then (false, acc, pos)
      else if b != (0x5C : UInt8) then
        parseJsonStrFullLoop bs endPos rem runStart (pos + 1) (acc.push b)
      else if !isValidUtf8SliceLoop bs pos (pos - runStart) runStart then
        (false, acc, pos)
      else
        let (ok, acc', pos') := parseJsonStrEscStep bs endPos pos acc
        if ok then parseJsonStrFullLoop bs endPos rem pos' pos' acc'
        else (false, acc', pos')

def parseJsonStrFull (bs : Array UInt8) (endPos pos : Nat) : Bool × Array UInt8 × Nat :=
  if Nat.ble endPos pos || bs.getD pos (0 : UInt8) != (0x22 : UInt8) then
    (false, emptyU8 0, pos)
  else
    let (okSimple, s0, slen, p1) := parseSimpleJsonStr bs endPos pos
    if okSimple then (true, bsSliceU8 bs s0 slen, p1)
    else parseJsonStrFullLoop bs endPos (endPos - pos) (pos + 1) (pos + 1) (emptyU8 16)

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
        let p1 := skipWs bs endPos (p + 1)
        if Nat.blt p1 endPos && bs.getD p1 (0 : UInt8) == (0x7D : UInt8) then
          (true, .jObj #[], p1 + 1)
        else
          parseJsonObjLoop bs endPos fuel p1 #[]
      else if b == (0x5B : UInt8) then
        let p1 := skipWs bs endPos (p + 1)
        if Nat.blt p1 endPos && bs.getD p1 (0 : UInt8) == (0x5D : UInt8) then
          (true, .jArr #[], p1 + 1)
        else
          parseJsonArrLoop bs endPos fuel p1 #[]
      else if b == (0x22 : UInt8) then
        let (ok, arr, p1) := parseJsonStrFull bs endPos p
        (ok, .jStr arr, p1)
      else if b == (0x74 : UInt8) then
        if matchKeyAt bs ⟨4, 0x65757274, 0x00000000, 0x00000000, 0x00000000⟩ endPos p then (true, .jBool true, p + 4)
        else (false, .jNull, p)
      else if b == (0x66 : UInt8) then
        if matchKeyAt bs ⟨5, 0x736C6166, 0x00000065, 0x00000000, 0x00000000⟩ endPos p then (true, .jBool false, p + 5)
        else (false, .jNull, p)
      else if b == (0x6E : UInt8) then
        if matchKeyAt bs ⟨4, 0x6C6C756E, 0x00000000, 0x00000000, 0x00000000⟩ endPos p then (true, .jNull, p + 4)
        else (false, .jNull, p)
      else if isDigitByte b then
        let (ok, n, p1) := parseJsonNat bs endPos p 32
        (ok, .jNat n, p1)
      else if b == (0x2D : UInt8) then
        -- Accept `-0` as `.jNat 0` (JSON numeric zero, `json_neg_zero.ndjson`), and negative ints as `.jNeg`!
        let (ok, n, p1) := parseJsonNat bs endPos (p + 1) 32
        if !ok then (false, .jNull, p)
        else if Nat.beq n 0 then (true, .jNat 0, p1)
        else (true, .jNeg n, p1)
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
  let fuel := natMin 2000000 ((lineEnd - lineStart) * 2 + 16)
  let (ok, v, p1) := parseJsonVal bs lineEnd fuel lineStart
  if !ok then (false, .jNull)
  else
    let p2 := skipWs bs lineEnd p1
    (Nat.beq p2 lineEnd, v)

def jObjGetLoop (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) :
    Nat → Nat → Option JVal
  | 0, _ => none
  | rem + 1, i =>
    if Nat.ble fields.size i then none
    else
      let (k, v) := fields.getD i (emptyU8 0, .jNull)
      if eqBytesKey k key then some v else jObjGetLoop fields key rem (i + 1)

@[inline] def jObjGet? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Option JVal :=
  jObjGetLoop fields key fields.size 0

def jValToNat? : JVal → Option Nat
  | .jNat n => some n
  | .jNull => none | .jBool _ => none | .jNeg _ => none
  | .jStr _ => none | .jArr _ => none | .jObj _ => none

def jValToStr? : JVal → Option (Array UInt8)
  | .jStr s => some s
  | .jNull => none | .jBool _ => none | .jNat _ => none
  | .jNeg _ => none | .jArr _ => none | .jObj _ => none

def jValToBool? : JVal → Option Bool
  | .jBool b => some b
  | .jNull => none | .jNat _ => none | .jNeg _ => none
  | .jStr _ => none | .jArr _ => none | .jObj _ => none

def jValToArr? : JVal → Option (Array JVal)
  | .jArr a => some a
  | .jNull => none | .jBool _ => none | .jNat _ => none
  | .jNeg _ => none | .jStr _ => none | .jObj _ => none

def jValToObj? : JVal → Option (Array (Array UInt8 × JVal))
  | .jObj o => some o
  | .jNull => none | .jBool _ => none | .jNat _ => none
  | .jNeg _ => none | .jStr _ => none | .jArr _ => none

def jObjGetNatGo (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Nat → Option Nat
  | 0 => match jObjGetLoop fields key fields.size 0 with | none => none | some v => jValToNat? v
  | r + 1 => jObjGetNatGo fields key r

@[inline] def jObjGetNat? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Option Nat :=
  jObjGetNatGo fields key 0

def jObjGetStrGo (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Nat → Option (Array UInt8)
  | 0 => match jObjGetLoop fields key fields.size 0 with | none => none | some v => jValToStr? v
  | r + 1 => jObjGetStrGo fields key r

@[inline] def jObjGetStr? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Option (Array UInt8) :=
  jObjGetStrGo fields key 0

def jObjGetBoolGo (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Nat → Option Bool
  | 0 => match jObjGetLoop fields key fields.size 0 with | none => none | some v => jValToBool? v
  | r + 1 => jObjGetBoolGo fields key r

@[inline] def jObjGetBool? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Option Bool :=
  jObjGetBoolGo fields key 0

def jObjGetArrGo (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Nat → Option (Array JVal)
  | 0 => match jObjGetLoop fields key fields.size 0 with | none => none | some v => jValToArr? v
  | r + 1 => jObjGetArrGo fields key r

@[inline] def jObjGetArr? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) : Option (Array JVal) :=
  jObjGetArrGo fields key 0

def jObjGetObjGo (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) :
    Nat → Option (Array (Array UInt8 × JVal))
  | 0 => match jObjGetLoop fields key fields.size 0 with | none => none | some v => jValToObj? v
  | r + 1 => jObjGetObjGo fields key r

@[inline] def jObjGetObj? (fields : Array (Array UInt8 × JVal)) (key : AsciiKey) :
    Option (Array (Array UInt8 × JVal)) :=
  jObjGetObjGo fields key 0

def keyInAllowedLoop (allowed : Array AsciiKey) (k : Array UInt8) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if Nat.ble allowed.size i then false
    else if eqBytesKey k (allowed.getD i default) then true
    else keyInAllowedLoop allowed k rem (i + 1)

/-- Verify every key in `fields` belongs to `allowed` and no key is duplicated (rejects unknown
keys such as legacy `forallE.pw` in `binder_pw_field.ndjson`!). -/
def jObjKeysAllowedAndNodup (fields : Array (Array UInt8 × JVal))
    (allowed : Array AsciiKey) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if Nat.ble fields.size i then true
      else
        let ki := (fields.getD i (emptyU8 0, .jNull)).1
        if !keyInAllowedLoop allowed ki allowed.size 0 then false
        else
          let rec dupChk : Nat → Nat → Bool
            | 0, _ => true
            | r + 1, j =>
              if Nat.ble fields.size j then true
              else if eqBytesArr (fields.getD j (emptyU8 0, .jNull)).1 ki then false
              else dupChk r (j + 1)
          if dupChk (fields.size - (i + 1)) (i + 1) then go rem (i + 1)
          else false
  go fields.size 0

/-! ## Compact ASCII Byte Constants (Zero `String` Literals) -/

def kMeta            : AsciiKey := ⟨ 4, 0x6174656D, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "meta"
def kExporter        : AsciiKey := ⟨ 8, 0x6F707865, 0x72657472, 0x00000000, 0x00000000⟩             -- "exporter"
def kFormat          : AsciiKey := ⟨ 6, 0x6D726F66, 0x00007461, 0x00000000, 0x00000000⟩                         -- "format"
def kLean            : AsciiKey := ⟨ 4, 0x6E61656C, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "lean"
def kName            : AsciiKey := ⟨ 4, 0x656D616E, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "name"
def kVersion         : AsciiKey := ⟨ 7, 0x73726576, 0x006E6F69, 0x00000000, 0x00000000⟩                   -- "version"
def kLean4Exp        : AsciiKey := ⟨11, 0x6E61656C, 0x70786534, 0x0074726F, 0x00000000⟩ -- "lean4export"
def kVer310          : AsciiKey := ⟨ 5, 0x2E312E33, 0x00000030, 0x00000000, 0x00000000⟩                               -- "3.1.0"
def kVer320          : AsciiKey := ⟨ 5, 0x2E322E33, 0x00000030, 0x00000000, 0x00000000⟩                               -- "3.2.0"
def kIn              : AsciiKey := ⟨ 2, 0x00006E69, 0x00000000, 0x00000000, 0x00000000⟩                                                 -- "in"
def kIl              : AsciiKey := ⟨ 2, 0x00006C69, 0x00000000, 0x00000000, 0x00000000⟩                                                 -- "il"
def kIe              : AsciiKey := ⟨ 2, 0x00006569, 0x00000000, 0x00000000, 0x00000000⟩                                                 -- "ie"
def kStr             : AsciiKey := ⟨ 3, 0x00727473, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "str"
def kNum             : AsciiKey := ⟨ 3, 0x006D756E, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "num"
def kPre             : AsciiKey := ⟨ 3, 0x00657270, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "pre"
def kI               : AsciiKey := ⟨ 1, 0x00000069, 0x00000000, 0x00000000, 0x00000000⟩                                                       -- "i"
def kSucc            : AsciiKey := ⟨ 4, 0x63637573, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "succ"
def kMax             : AsciiKey := ⟨ 3, 0x0078616D, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "max"
def kIMax            : AsciiKey := ⟨ 4, 0x78616D69, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "imax"
def kParam           : AsciiKey := ⟨ 5, 0x61726170, 0x0000006D, 0x00000000, 0x00000000⟩                               -- "param"
def kBVar            : AsciiKey := ⟨ 4, 0x72617662, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "bvar"
def kSort            : AsciiKey := ⟨ 4, 0x74726F73, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "sort"
def kConst           : AsciiKey := ⟨ 5, 0x736E6F63, 0x00000074, 0x00000000, 0x00000000⟩                               -- "const"
def kApp             : AsciiKey := ⟨ 3, 0x00707061, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "app"
def kLam             : AsciiKey := ⟨ 3, 0x006D616C, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "lam"
def kForallE         : AsciiKey := ⟨ 7, 0x61726F66, 0x00456C6C, 0x00000000, 0x00000000⟩                   -- "forallE"
def kLetE            : AsciiKey := ⟨ 4, 0x4574656C, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "letE"
def kProj            : AsciiKey := ⟨ 4, 0x6A6F7270, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "proj"
def kNatVal          : AsciiKey := ⟨ 6, 0x5674616E, 0x00006C61, 0x00000000, 0x00000000⟩                         -- "natVal"
def kStrVal          : AsciiKey := ⟨ 6, 0x56727473, 0x00006C61, 0x00000000, 0x00000000⟩                         -- "strVal"
def kByteArrayVal    : AsciiKey := ⟨12, 0x65747962, 0x61727241, 0x6C615679, 0x00000000⟩ -- "byteArrayVal"
def kMData           : AsciiKey := ⟨ 5, 0x7461646D, 0x00000061, 0x00000000, 0x00000000⟩                               -- "mdata"
def kUs              : AsciiKey := ⟨ 2, 0x00007375, 0x00000000, 0x00000000, 0x00000000⟩                                                 -- "us"
def kFn              : AsciiKey := ⟨ 2, 0x00006E66, 0x00000000, 0x00000000, 0x00000000⟩                                                 -- "fn"
def kArg             : AsciiKey := ⟨ 3, 0x00677261, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "arg"
def kType            : AsciiKey := ⟨ 4, 0x65707974, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "type"
def kBody            : AsciiKey := ⟨ 4, 0x79646F62, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "body"
def kValue           : AsciiKey := ⟨ 5, 0x756C6176, 0x00000065, 0x00000000, 0x00000000⟩                               -- "value"
def kNondep          : AsciiKey := ⟨ 6, 0x646E6F6E, 0x00007065, 0x00000000, 0x00000000⟩                         -- "nondep"
def kTypeName        : AsciiKey := ⟨ 8, 0x65707974, 0x656D614E, 0x00000000, 0x00000000⟩             -- "typeName"
def kIdx             : AsciiKey := ⟨ 3, 0x00786469, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "idx"
def kStruct          : AsciiKey := ⟨ 6, 0x75727473, 0x00007463, 0x00000000, 0x00000000⟩                         -- "struct"
def kExpr            : AsciiKey := ⟨ 4, 0x72707865, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "expr"
def kDef             : AsciiKey := ⟨ 3, 0x00666564, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "def"
def kThm             : AsciiKey := ⟨ 3, 0x006D6874, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "thm"
def kOpaque          : AsciiKey := ⟨ 6, 0x7161706F, 0x00006575, 0x00000000, 0x00000000⟩                         -- "opaque"
def kAxiom           : AsciiKey := ⟨ 5, 0x6F697861, 0x0000006D, 0x00000000, 0x00000000⟩                               -- "axiom"
def kQuot            : AsciiKey := ⟨ 4, 0x746F7571, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "quot"
def kInductive       : AsciiKey := ⟨ 9, 0x75646E69, 0x76697463, 0x00000065, 0x00000000⟩      -- "inductive"
def kLevelParams     : AsciiKey := ⟨11, 0x6576656C, 0x7261506C, 0x00736D61, 0x00000000⟩
def kHints           : AsciiKey := ⟨ 5, 0x746E6968, 0x00000073, 0x00000000, 0x00000000⟩                               -- "hints"
def kSafety          : AsciiKey := ⟨ 6, 0x65666173, 0x00007974, 0x00000000, 0x00000000⟩                         -- "safety"
def kIsUnsafe        : AsciiKey := ⟨ 8, 0x6E557369, 0x65666173, 0x00000000, 0x00000000⟩             -- "isUnsafe"
def kSafe            : AsciiKey := ⟨ 4, 0x65666173, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "safe"
def kAbbrev          : AsciiKey := ⟨ 6, 0x72626261, 0x00007665, 0x00000000, 0x00000000⟩                         -- "abbrev"
def kRegular         : AsciiKey := ⟨ 7, 0x75676572, 0x0072616C, 0x00000000, 0x00000000⟩                   -- "regular"
def kTypes           : AsciiKey := ⟨ 5, 0x65707974, 0x00000073, 0x00000000, 0x00000000⟩                               -- "types"
def kCtors           : AsciiKey := ⟨ 5, 0x726F7463, 0x00000073, 0x00000000, 0x00000000⟩                               -- "ctors"
def kRecs            : AsciiKey := ⟨ 4, 0x73636572, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "recs"
def kAll             : AsciiKey := ⟨ 3, 0x006C6C61, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "all"
def kCidx            : AsciiKey := ⟨ 4, 0x78646963, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "cidx"
def kNumParams       : AsciiKey := ⟨ 9, 0x506D756E, 0x6D617261, 0x00000073, 0x00000000⟩     -- "numParams"
def kNumFields       : AsciiKey := ⟨ 9, 0x466D756E, 0x646C6569, 0x00000073, 0x00000000⟩     -- "numFields"
def kNumIndices      : AsciiKey := ⟨10, 0x496D756E, 0x6369646E, 0x00007365, 0x00000000⟩ -- "numIndices"
def kNumNested       : AsciiKey := ⟨ 9, 0x4E6D756E, 0x65747365, 0x00000064, 0x00000000⟩     -- "numNested"
def kNumMotives      : AsciiKey := ⟨10, 0x4D6D756E, 0x7669746F, 0x00007365, 0x00000000⟩ -- "numMotives"
def kNumMinors       : AsciiKey := ⟨ 9, 0x4D6D756E, 0x726F6E69, 0x00000073, 0x00000000⟩     -- "numMinors"
def kInduct          : AsciiKey := ⟨ 6, 0x75646E69, 0x00007463, 0x00000000, 0x00000000⟩                         -- "induct"
def kKind            : AsciiKey := ⟨ 4, 0x646E696B, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "kind"
def kK               : AsciiKey := ⟨ 1, 0x0000006B, 0x00000000, 0x00000000, 0x00000000⟩                                                       -- "k"
def kRules           : AsciiKey := ⟨ 5, 0x656C7572, 0x00000073, 0x00000000, 0x00000000⟩                               -- "rules"
def kCtor            : AsciiKey := ⟨ 4, 0x726F7463, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "ctor"
def kNfields         : AsciiKey := ⟨ 7, 0x6569666E, 0x0073646C, 0x00000000, 0x00000000⟩                   -- "nfields"
def kRhs             : AsciiKey := ⟨ 3, 0x00736872, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "rhs"
def kLift            : AsciiKey := ⟨ 4, 0x7466696C, 0x00000000, 0x00000000, 0x00000000⟩                                     -- "lift"
def kInd             : AsciiKey := ⟨ 3, 0x00646E69, 0x00000000, 0x00000000, 0x00000000⟩                                           -- "ind"
def kBinderInfo      : AsciiKey := ⟨10, 0x646E6962, 0x6E497265, 0x00006F66, 0x00000000⟩
def kIsImpredicative : AsciiKey := ⟨15, 0x6D497369, 0x64657270, 0x74616369, 0x00657669⟩
def kIsK             : AsciiKey := ⟨ 3, 0x004B7369, 0x00000000, 0x00000000, 0x00000000⟩
def kHasProjections  : AsciiKey := ⟨14, 0x50736168, 0x656A6F72, 0x6F697463, 0x0000736E⟩
def kHasEta          : AsciiKey := ⟨ 6, 0x45736168, 0x00006174, 0x00000000, 0x00000000⟩
def kHasLargeElim    : AsciiKey := ⟨12, 0x4C736168, 0x65677261, 0x6D696C45, 0x00000000⟩
def kIsRec           : AsciiKey := ⟨ 5, 0x65527369, 0x00000063, 0x00000000, 0x00000000⟩
def kIsReflexive     : AsciiKey := ⟨11, 0x65527369, 0x78656C66, 0x00657669, 0x00000000⟩
def nmRecUnder       : Array UInt8 := #[0x72,0x65,0x63,0x5F]

-- Canonical Lean role name components (zero `String`, matched purely by `(parent, bytes)`)
def nmNat            : AsciiKey := ⟨ 3, 0x0074614E, 0x00000000, 0x00000000, 0x00000000⟩
def nmZero           : AsciiKey := ⟨ 4, 0x6F72657A, 0x00000000, 0x00000000, 0x00000000⟩
def nmSucc           : AsciiKey := ⟨ 4, 0x63637573, 0x00000000, 0x00000000, 0x00000000⟩
def nmRec            : AsciiKey := ⟨ 3, 0x00636572, 0x00000000, 0x00000000, 0x00000000⟩
def nmPred           : AsciiKey := ⟨ 4, 0x64657270, 0x00000000, 0x00000000, 0x00000000⟩
def nmAdd            : AsciiKey := ⟨ 3, 0x00646461, 0x00000000, 0x00000000, 0x00000000⟩
def nmSub            : AsciiKey := ⟨ 3, 0x00627573, 0x00000000, 0x00000000, 0x00000000⟩
def nmMul            : AsciiKey := ⟨ 3, 0x006C756D, 0x00000000, 0x00000000, 0x00000000⟩
def nmPow            : AsciiKey := ⟨ 3, 0x00776F70, 0x00000000, 0x00000000, 0x00000000⟩
def nmBeq            : AsciiKey := ⟨ 3, 0x00716562, 0x00000000, 0x00000000, 0x00000000⟩
def nmBle            : AsciiKey := ⟨ 3, 0x00656C62, 0x00000000, 0x00000000, 0x00000000⟩
def nmBool           : AsciiKey := ⟨ 4, 0x6C6F6F42, 0x00000000, 0x00000000, 0x00000000⟩
def nmFalseCap       : AsciiKey := ⟨ 5, 0x736C6146, 0x00000065, 0x00000000, 0x00000000⟩
def nmFalseLow       : AsciiKey := ⟨ 5, 0x736C6166, 0x00000065, 0x00000000, 0x00000000⟩
def nmTrueCap        : AsciiKey := ⟨ 4, 0x65757254, 0x00000000, 0x00000000, 0x00000000⟩
def nmTrueLow        : AsciiKey := ⟨ 4, 0x65757274, 0x00000000, 0x00000000, 0x00000000⟩
def nmEq             : AsciiKey := ⟨ 2, 0x00007145, 0x00000000, 0x00000000, 0x00000000⟩
def nmRefl           : AsciiKey := ⟨ 4, 0x6C666572, 0x00000000, 0x00000000, 0x00000000⟩
def nmPUnit          : AsciiKey := ⟨ 5, 0x696E5550, 0x00000074, 0x00000000, 0x00000000⟩
def nmUnit           : AsciiKey := ⟨ 4, 0x74696E75, 0x00000000, 0x00000000, 0x00000000⟩
def nmEmpty          : AsciiKey := ⟨ 5, 0x74706D45, 0x00000079, 0x00000000, 0x00000000⟩
def nmQuot           : AsciiKey := ⟨ 4, 0x746F7551, 0x00000000, 0x00000000, 0x00000000⟩
def nmMk             : AsciiKey := ⟨ 2, 0x00006B6D, 0x00000000, 0x00000000, 0x00000000⟩
def nmLift           : AsciiKey := ⟨ 4, 0x7466696C, 0x00000000, 0x00000000, 0x00000000⟩
def nmInd            : AsciiKey := ⟨ 3, 0x00646E69, 0x00000000, 0x00000000, 0x00000000⟩
def nmSound          : AsciiKey := ⟨ 5, 0x6E756F73, 0x00000064, 0x00000000, 0x00000000⟩
def nmPropext        : AsciiKey := ⟨ 7, 0x706F7270, 0x00747865, 0x00000000, 0x00000000⟩
def nmClassical      : AsciiKey := ⟨ 9, 0x73616C43, 0x61636973, 0x0000006C, 0x00000000⟩
def nmChoice         : AsciiKey := ⟨ 6, 0x696F6863, 0x00006563, 0x00000000, 0x00000000⟩
def nmSorryAx        : AsciiKey := ⟨ 7, 0x72726F73, 0x00784179, 0x00000000, 0x00000000⟩
def nmString         : AsciiKey := ⟨ 6, 0x69727453, 0x0000676E, 0x00000000, 0x00000000⟩
def nmOfList         : AsciiKey := ⟨ 6, 0x694C666F, 0x00007473, 0x00000000, 0x00000000⟩
def nmList           : AsciiKey := ⟨ 4, 0x7473694C, 0x00000000, 0x00000000, 0x00000000⟩
def nmNil            : AsciiKey := ⟨ 3, 0x006C696E, 0x00000000, 0x00000000, 0x00000000⟩
def nmCons           : AsciiKey := ⟨ 4, 0x736E6F63, 0x00000000, 0x00000000, 0x00000000⟩
def nmChar           : AsciiKey := ⟨ 4, 0x72616843, 0x00000000, 0x00000000, 0x00000000⟩
def nmOfNat          : AsciiKey := ⟨ 5, 0x614E666F, 0x00000074, 0x00000000, 0x00000000⟩
def nmAnd            : AsciiKey := ⟨ 3, 0x00646E41, 0x00000000, 0x00000000, 0x00000000⟩
def nmIntro          : AsciiKey := ⟨ 5, 0x72746E69, 0x0000006F, 0x00000000, 0x00000000⟩
def nmIff            : AsciiKey := ⟨ 3, 0x00666649, 0x00000000, 0x00000000, 0x00000000⟩
def nmNonempty       : AsciiKey := ⟨ 8, 0x656E6F4E, 0x7974706D, 0x00000000, 0x00000000⟩
def nmLean           : AsciiKey := ⟨ 4, 0x6E61654C, 0x00000000, 0x00000000, 0x00000000⟩
def nmTrustComp      : AsciiKey := ⟨13, 0x73757274, 0x6D6F4374, 0x656C6970, 0x00000072⟩
def nmReduceBool     : AsciiKey := ⟨10, 0x75646572, 0x6F426563, 0x00006C6F, 0x00000000⟩
def nmReduceNat      : AsciiKey := ⟨ 9, 0x75646572, 0x614E6563, 0x00000074, 0x00000000⟩
def nmOfReduceBool   : AsciiKey := ⟨12, 0x6552666F, 0x65637564, 0x6C6F6F42, 0x00000000⟩
def nmOfReduceNat    : AsciiKey := ⟨11, 0x6552666F, 0x65637564, 0x0074614E, 0x00000000⟩

/-! ## Dense Paged + Sparse Export-ID Partial Map (`ExportIdMap`, Fix #4 + O(1) Paged RC=1) -/

def idPageShift : Nat := 18
def idPageSize  : Nat := 262144
def idPageMask  : Nat := 0x3FFFF

/-- Partial map from arbitrary external `lean4export` IDs (`in`, `il`, `ie`) to dense
internal table slots (`UInt32`). Contiguous streams hit O(1) fixed-size `2^18`-entry dense
pages (capped at `≤ 2 MiB`/page even on `100M`-node corpora, zero doubling copy storms);
gaps and out-of-order IDs (`{"in":99,…}`) spill cleanly into `EnvHashMap64`. -/
structure ExportIdMap where
  densePages : Array (Array UInt32)
  emptyPage  : Array UInt32
  denseSize  : Nat
  sparse     : EnvHashMap64
  bigK       : Array Nat
  bigV       : Array UInt32
  deriving Inhabited

namespace ExportIdMap

def empty (cap : Nat := 128) : ExportIdMap :=
  let c := natMin cap idPageSize
  let pg0 := envEmptyU32 c
  { densePages := (Array.emptyWithCapacity 16).push pg0
    emptyPage  := envEmptyU32 0
    denseSize  := 0
    sparse     := EnvHashMap64.empty 16
    bigK       := envEmptyNat 4 0
    bigV       := envEmptyU32 4 }

/-- Pre-bind external ID `0` to dense slot `0` (for implicit `Name.anonymous` / `Level.zero`). -/
def singletonZero (cap : Nat := 128) : ExportIdMap :=
  let c := natMin cap idPageSize
  let pg0 := (envEmptyU32 c).push 0
  { densePages := (Array.emptyWithCapacity 16).push pg0
    emptyPage  := envEmptyU32 0
    denseSize  := 1
    sparse     := EnvHashMap64.empty 16
    bigK       := envEmptyNat 4 0
    bigV       := envEmptyU32 4 }

@[inline] def isDenseOnly (m : ExportIdMap) : Bool :=
  m.sparse.len == (0 : UInt32) && Nat.beq m.bigK.size 0

def findBigLoop (ks : Array Nat) (vs : Array UInt32) (target : Nat) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble ks.size i then notFound32
    else if Nat.beq (ks.getD i 0) target then vs.getD i notFound32
    else findBigLoop ks vs target rem (i + 1)

@[inline] def lookupSparse (m : ExportIdMap) (extId : Nat) : UInt32 :=
  if Nat.blt extId 0x7FFFFFFFFFFFFFFE then
    m.sparse.getRaw (UInt64.ofNat extId)
  else
    findBigLoop m.bigK m.bigV extId m.bigK.size 0

def getSlotGo (m : ExportIdMap) (extId : Nat) : Nat → UInt32
  | 0 =>
    if Nat.blt extId m.denseSize then
      let pg := m.densePages.getD (extId >>> idPageShift) m.emptyPage
      let v := (pg.getD (extId &&& idPageMask) notFound32) ||| (0 : UInt32)
      if v != notFound32 then v
      else if m.isDenseOnly then notFound32
      else m.lookupSparse extId
    else if m.isDenseOnly then notFound32
    else m.lookupSparse extId
  | r + 1 => getSlotGo m extId r

@[inline] def getSlot (m : ExportIdMap) (extId : Nat) : UInt32 :=
  getSlotGo m extId 0

/-- Bind `extId ↦ slot` in-place (strict RC=1). Returns `(false, m)` if `extId` is already bound! -/
def insertSlotGo (m : ExportIdMap) (extId : Nat) (slot : UInt32) : Nat → Bool × ExportIdMap
  | 0 =>
    if m.getSlot extId != notFound32 then (false, m)
    else
      let slot := slot ||| (0 : UInt32)
      let ⟨densePages, emptyPage, denseSize, sparse, bigK, bigV⟩ := m
      if Nat.beq extId denseSize then
        let pgIdx := extId >>> idPageShift
        if Nat.blt pgIdx densePages.size then
          let pg := densePages.getD pgIdx emptyPage
          let cleared := densePages.setIfInBounds pgIdx emptyPage
          let pg' := pg.push slot
          (true, ⟨cleared.setIfInBounds pgIdx pg', emptyPage, denseSize + 1, sparse, bigK, bigV⟩)
        else
          let pgNew := (envEmptyU32 1024).push slot
          (true, ⟨densePages.push pgNew, emptyPage, denseSize + 1, sparse, bigK, bigV⟩)
      else if Nat.blt extId denseSize then
        let pgIdx := extId >>> idPageShift
        let off := extId &&& idPageMask
        let pg := densePages.getD pgIdx emptyPage
        let cleared := densePages.setIfInBounds pgIdx emptyPage
        let pg' := pg.setIfInBounds off slot
        (true, ⟨cleared.setIfInBounds pgIdx pg', emptyPage, denseSize, sparse, bigK, bigV⟩)
      else if Nat.blt extId 0x7FFFFFFFFFFFFFFE then
        (true, ⟨densePages, emptyPage, denseSize, sparse.insert (UInt64.ofNat extId) slot, bigK, bigV⟩)
      else
        (true, ⟨densePages, emptyPage, denseSize, sparse, bigK.push extId, bigV.push slot⟩)
  | r + 1 => insertSlotGo m extId slot r

@[inline] def insertSlot (m : ExportIdMap) (extId : Nat) (slot : UInt32) : Bool × ExportIdMap :=
  insertSlotGo m extId slot 0

end ExportIdMap

/-! ## Canonical `ExportNameTable` (Deduplicated Lean `Name`s + Full `Role` Mapping) -/

/-- Special pinned-name classification marker for `sorryAx` (tolerated as declaration, never installed!). -/
def cidSorryAxMarker : ConstId := 0xFFFFFFF0

/-- Canonical Lean `Name` table supporting both O(1) dense push (for `Olean.lean`) and
sparse external export IDs with exact canonical deduplication (for `Export.lean`). -/
structure ExportNameTable where
  parent    : Array UInt32
  hash32    : Array UInt32
  nsGroup   : Array UInt32
  pinnedCid : Array UInt32      -- pinned `0..49`, `cidSorryAxMarker`, or `notFound32`
  assigned  : Array UInt32      -- assigned `ConstId` once declared (`notFound32` if undeclared)
  isClassNm : Array UInt8       -- `1` if name is top-level `Classical`
  isLeanNs  : Array UInt8       -- `1` if name is top-level `Lean`
  inertKind : Array UInt8       -- `0` = normal, `1` = `sorryAx`, `2` = compiler-trust
  canonKey  : Array (Key .anon) -- exact `Key .anon` (`.role r` or injective `.id`)
  compKind  : Array UInt8       -- `0` = anon, `1` = str, `2` = num
  strOff    : Array UInt32
  strLen    : Array UInt32
  strBuf    : Array UInt8
  numVal    : Array Nat
  dedupHead : ShardedEnvMap64
  dedupNext : Array UInt32
  idMap     : ExportIdMap
  deriving Inhabited

namespace ExportNameTable

def mkAnonIdKey (h32 : UInt32) (canonSlot : Nat) : Key .anon :=
  let b0 := pushU32LEBytes (pushU32LEBytes (emptyU8 64) h32) (UInt32.ofNat canonSlot)
  let b1 := appendU8ArrLoop (mkFillU8 56 0) 56 0 b0
  .id ⟨ByteArray.mk b1⟩

def empty (cap : Nat := 256) : ExportNameTable :=
  { parent    := (envEmptyU32 cap).push 0
    hash32    := (envEmptyU32 cap).push (0x13579BDF : UInt32)
    nsGroup   := (envEmptyU32 cap).push 1
    pinnedCid := (envEmptyU32 cap).push notFound32
    assigned  := (envEmptyU32 cap).push notFound32
    isClassNm := (envEmptyU8 cap).push 0
    isLeanNs  := (envEmptyU8 cap).push 0
    inertKind := (envEmptyU8 cap).push 0
    canonKey  := (Array.emptyWithCapacity cap).push (mkAnonIdKey (0x13579BDF : UInt32) 0)
    compKind  := (envEmptyU8 cap).push 0
    strOff    := (envEmptyU32 cap).push 0
    strLen    := (envEmptyU32 cap).push 0
    strBuf    := envEmptyU8 (cap * 6)
    numVal    := (envEmptyNat cap 0).push 0
    dedupHead := ShardedEnvMap64.empty (natMax 16 (cap / 8))
    dedupNext := (envEmptyU32 cap).push notFound32
    idMap     := ExportIdMap.singletonZero cap }

@[inline] def size (t : ExportNameTable) : Nat := t.parent.size

def classifyEntry0 (idx : Nat) :
    Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq idx 0 then (0, nmNat, cidNat, some .nat, false, false, 0)
  else if Nat.beq idx 1 then (0, nmBool, cidBool, some .bool, false, false, 0)
  else if Nat.beq idx 2 then (0, nmEq, cidEq, some .eq, false, false, 0)
  else if Nat.beq idx 3 then (0, nmPUnit, cidPUnit, some .punit, false, false, 0)
  else if Nat.beq idx 4 then (0, nmEmpty, cidEmpty, some .empty, false, false, 0)
  else if Nat.beq idx 5 then (0, nmFalseCap, cidFalse, some .false, false, false, 0)
  else if Nat.beq idx 6 then (0, nmTrueCap, notFound32, some .true, false, false, 0)
  else if Nat.beq idx 7 then (0, nmQuot, cidQuot, some .quot, false, false, 0)
  else if Nat.beq idx 8 then (0, nmPropext, cidPropext, some .propext, false, false, 0)
  else if Nat.beq idx 9 then (0, nmSorryAx, cidSorryAxMarker, some .sorryAx, false, false, 0)
  else if Nat.beq idx 10 then (0, nmString, cidString, some .string, false, false, 0)
  else if Nat.beq idx 11 then (0, nmList, cidList, some .list, false, false, 0)
  else if Nat.beq idx 12 then (0, nmChar, cidChar, some .char, false, false, 0)
  else if Nat.beq idx 13 then (0, nmAnd, cidAnd, some .and, false, false, 0)
  else (0, nmIff, notFound32, some .iff, false, false, 0)

def classifyEntry1 (idx : Nat) :
    Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq idx 15 then (0, nmNonempty, notFound32, some .nonempty, false, false, 0)
  else if Nat.beq idx 16 then (0, nmClassical, notFound32, none, true, false, 0)
  else if Nat.beq idx 17 then (0, nmLean, notFound32, none, false, true, 0)
  else if Nat.beq idx 18 then (1, nmZero, cidNatZero, some .natZero, false, false, 0)
  else if Nat.beq idx 19 then (1, nmSucc, cidNatSucc, some .natSucc, false, false, 0)
  else if Nat.beq idx 20 then (1, nmRec, cidNatRec, some .natRec, false, false, 0)
  else if Nat.beq idx 21 then (1, nmPred, cidNatPred, some .natPred, false, false, 0)
  else if Nat.beq idx 22 then (1, nmAdd, cidNatAdd, some .natAdd, false, false, 0)
  else if Nat.beq idx 23 then (1, nmSub, cidNatSub, some .natSub, false, false, 0)
  else if Nat.beq idx 24 then (1, nmMul, cidNatMul, some .natMul, false, false, 0)
  else if Nat.beq idx 25 then (1, nmPow, cidNatPow, some .natPow, false, false, 0)
  else if Nat.beq idx 26 then (1, nmBeq, cidNatBeq, some .natBeq, false, false, 0)
  else if Nat.beq idx 27 then (1, nmBle, cidNatBle, some .natBle, false, false, 0)
  else if Nat.beq idx 28 then (5, nmFalseLow, cidBoolFalse, some .boolFalse, false, false, 0)
  else (5, nmTrueLow, cidBoolTrue, some .boolTrue, false, false, 0)

def classifyEntry2 (idx : Nat) :
    Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq idx 30 then (5, nmRec, cidBoolRec, some .boolRec, false, false, 0)
  else if Nat.beq idx 31 then (9, nmRefl, cidEqRefl, some .eqRefl, false, false, 0)
  else if Nat.beq idx 32 then (9, nmRec, cidEqRec, some .eqRec, false, false, 0)
  else if Nat.beq idx 33 then (12, nmUnit, cidPUnitUnit, some .punitUnit, false, false, 0)
  else if Nat.beq idx 34 then (12, nmRec, cidPUnitRec, some .punitRec, false, false, 0)
  else if Nat.beq idx 35 then (15, nmRec, cidEmptyRec, some .emptyRec, false, false, 0)
  else if Nat.beq idx 36 then (17, nmRec, cidFalseRec, some .falseRec, false, false, 0)
  else if Nat.beq idx 37 then (19, nmIntro, notFound32, some .trueIntro, false, false, 0)
  else if Nat.beq idx 38 then (21, nmIntro, cidAndIntro, some .andIntro, false, false, 0)
  else if Nat.beq idx 39 then (21, nmRec, cidAndRec, some .andRec, false, false, 0)
  else if Nat.beq idx 40 then (24, nmIntro, notFound32, some .iffIntro, false, false, 0)
  else if Nat.beq idx 41 then (24, nmRec, notFound32, some .iffRec, false, false, 0)
  else if Nat.beq idx 42 then (27, nmIntro, notFound32, some .nonemptyIntro, false, false, 0)
  else (27, nmRec, notFound32, some .nonemptyRec, false, false, 0)

def classifyEntry3 (idx : Nat) :
    Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq idx 44 then (30, nmNil, cidListNil, some .listNil, false, false, 0)
  else if Nat.beq idx 45 then (30, nmCons, cidListCons, some .listCons, false, false, 0)
  else if Nat.beq idx 46 then (33, nmMk, cidQuotMk, some .quotMk, false, false, 0)
  else if Nat.beq idx 47 then (33, nmLift, cidQuotLift, some .quotLift, false, false, 0)
  else if Nat.beq idx 48 then (33, nmInd, cidQuotInd, some .quotInd, false, false, 0)
  else if Nat.beq idx 49 then (33, nmSound, cidQuotSound, some .quotSound, false, false, 0)
  else if Nat.beq idx 50 then (38, nmOfList, cidStringOfList, some .stringOfList, false, false, 0)
  else if Nat.beq idx 51 then (40, nmOfNat, cidCharOfNat, some .charOfNat, false, false, 0)
  else if Nat.beq idx 52 then (200, nmChoice, cidChoice, some .choice, false, false, 0)
  else if Nat.beq idx 53 then (201, nmTrustComp, notFound32, some .trustCompiler, false, false, 2)
  else if Nat.beq idx 54 then (201, nmReduceBool, notFound32, some .reduceBool, false, false, 2)
  else if Nat.beq idx 55 then (201, nmReduceNat, notFound32, some .reduceNat, false, false, 2)
  else if Nat.beq idx 56 then (201, nmOfReduceBool, notFound32, some .ofReduceBool, false, false, 2)
  else (201, nmOfReduceNat, notFound32, some .ofReduceNat, false, false, 2)

def classifyEntryGo (i : Nat) :
    Nat → Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8
  | 0 =>
    if Nat.blt i 15 then classifyEntry0 i
    else if Nat.blt i 30 then classifyEntry1 i
    else if Nat.blt i 44 then classifyEntry2 i
    else classifyEntry3 i
  | r + 1 => classifyEntryGo i r

@[inline] def classifyEntry (i : Nat) :
    Nat × AsciiKey × ConstId × Option Role × Bool × Bool × UInt8 :=
  classifyEntryGo i 0

def classifyScanLoop (tag : Nat) (seg : Array UInt8) :
    Nat → Nat → ConstId × Option Role × Bool × Bool × UInt8
  | 0, _ => (notFound32, none, false, false, 0)
  | rem + 1, i =>
    let (et, k, cid, rOpt, isCls, isLn, inert) := classifyEntry i
    if Nat.beq et tag && eqBytesKey seg k then (cid, rOpt, isCls, isLn, inert)
    else classifyScanLoop tag seg rem (i + 1)

def classifyNonRoleStrFields (isClassNm isLeanNs : Array UInt8) (preIdx : Nat) (seg : Array UInt8) :
    ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq (isClassNm.getD preIdx 0).toNat 1 then classifyScanLoop 200 seg 1 52
  else if Nat.beq (isLeanNs.getD preIdx 0).toNat 1 then classifyScanLoop 201 seg 5 53
  else (notFound32, none, false, false, 0)

/-- Classify `(preSlot, seg)` using destructured arrays (never borrows `ExportNameTable`). -/
def classifyStrNameFields (canonKey : Array (Key .anon)) (isClassNm isLeanNs : Array UInt8)
    (preIdx : Nat) (seg : Array UInt8) :
    ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq preIdx 0 then classifyScanLoop 0 seg 18 0
  else match canonKey.getD preIdx (.id conIxZeroAddr) with
    | .role r =>
      let rt := r.toIdx + 1
      if Nat.beq rt 1 then classifyScanLoop 1 seg 10 18
      else classifyScanLoop rt seg 24 28
    | .id _ => classifyNonRoleStrFields isClassNm isLeanNs preIdx seg
    | .aux _ _ => classifyNonRoleStrFields isClassNm isLeanNs preIdx seg

def strHash63 (preIdx : Nat) (seg : Array UInt8) : UInt64 :=
  let h32 := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 (UInt32.ofNat preIdx) (0x53545231 : UInt32))
  let k := (mix58 ((UInt64.ofNat preIdx) ||| ((1 : UInt64) <<< (32 : UInt64))) h32.toUInt64) &&& keyMask63
  if k == (0 : UInt64) || k == emptyKey64 then (1 : UInt64) else k

def numHash63 (preIdx nv : Nat) : UInt64 :=
  let k := (mix58 ((UInt64.ofNat preIdx) ||| ((2 : UInt64) <<< (32 : UInt64))) (UInt64.ofNat nv)) &&& keyMask63
  if k == (0 : UInt64) || k == emptyKey64 then (2 : UInt64) else k

def findExistingStrFields (compKind : Array UInt8) (parent strOff strLen dedupNext : Array UInt32)
    (strBuf : Array UInt8) (preIdx : UInt32) (seg : Array UInt8) :
    Nat → UInt32 → UInt32
  | 0, cur => if cur == notFound32 then notFound32 else fallbackSentinel32
  | fuel + 1, cur =>
    if cur == notFound32 then notFound32
    else
      let ci := cur.toNat
      if compKind.getD ci 0 == (1 : UInt8) &&
         parent.getD ci notFound32 == preIdx &&
         eqSliceBytes strBuf (strOff.getD ci 0).toNat (strLen.getD ci 0).toNat seg then
        cur
      else
        findExistingStrFields compKind parent strOff strLen dedupNext strBuf preIdx seg fuel
          (dedupNext.getD ci notFound32)

def findExistingNumFields (compKind : Array UInt8) (parent dedupNext : Array UInt32)
    (numVal : Array Nat) (preIdx : UInt32) (nv : Nat) :
    Nat → UInt32 → UInt32
  | 0, cur => if cur == notFound32 then notFound32 else fallbackSentinel32
  | fuel + 1, cur =>
    if cur == notFound32 then notFound32
    else
      let ci := cur.toNat
      if compKind.getD ci 0 == (2 : UInt8) &&
         parent.getD ci notFound32 == preIdx &&
         Nat.beq (numVal.getD ci 0) nv then
        cur
      else
        findExistingNumFields compKind parent dedupNext numVal preIdx nv fuel
          (dedupNext.getD ci notFound32)

@[inline] def findExistingStrLoop (t : ExportNameTable) (preIdx : UInt32) (seg : Array UInt8)
    (fuel : Nat) (cur : UInt32) : UInt32 :=
  findExistingStrFields t.compKind t.parent t.strOff t.strLen t.dedupNext t.strBuf preIdx seg fuel cur

@[inline] def findExistingNumLoop (t : ExportNameTable) (preIdx : UInt32) (nv : Nat)
    (fuel : Nat) (cur : UInt32) : UInt32 :=
  findExistingNumFields t.compKind t.parent t.dedupNext t.numVal preIdx nv fuel cur

/-- Append a new string component at `preIdx` (strict line-1 destructure → RC=1 in-place!). -/
def pushStr (t : ExportNameTable) (preIdx : Nat) (seg : Array UInt8) : ExportNameTable :=
  let ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
       canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩ := t
  let newSlot := parent.size
  let ph := hash32.getD preIdx (0x13579BDF : UInt32)
  let h := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 ph (0x2E : UInt32))
  let ng :=
    if isGeneratedComponent seg 0 seg.size then nsGroup.getD preIdx (1 : UInt32)
    else if Nat.beq preIdx 0 then hashToNsGroup23 h
    else hashToNsGroup23 ph
  let (pin, roleOpt, isCls, isLn, inert) := classifyStrNameFields canonKey isClassNm isLeanNs preIdx seg
  let key : Key .anon := match roleOpt with
    | some r => .role r
    | none => mkAnonIdKey h newSlot
  let sOff := strBuf.size
  let h63 := strHash63 preIdx seg
  let oldHead := dedupHead.getRaw h63
  ⟨parent.push (UInt32.ofNat preIdx),
   hash32.push h,
   nsGroup.push ng,
   pinnedCid.push pin,
   assigned.push notFound32,
   isClassNm.push (if isCls then (1 : UInt8) else (0 : UInt8)),
   isLeanNs.push (if isLn then (1 : UInt8) else (0 : UInt8)),
   inertKind.push inert,
   canonKey.push key,
   compKind.push 1,
   strOff.push (UInt32.ofNat sOff),
   strLen.push (UInt32.ofNat seg.size),
   appendU8ArrLoop seg seg.size 0 strBuf,
   numVal.push 0,
   dedupHead.insert h63 (UInt32.ofNat newSlot),
   dedupNext.push oldHead,
   idMap⟩

/-- Append a new numeric component at `preIdx` (strict line-1 destructure → RC=1 in-place!). -/
def pushNum (t : ExportNameTable) (preIdx numValIn : Nat) : ExportNameTable :=
  let ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
       canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩ := t
  let newSlot := parent.size
  let ph := hash32.getD preIdx (0x13579BDF : UInt32)
  let h := mixHash32 ph (UInt32.ofNat numValIn)
  let ng := nsGroup.getD preIdx (1 : UInt32)
  let key := mkAnonIdKey h newSlot
  let h63 := numHash63 preIdx numValIn
  let oldHead := dedupHead.getRaw h63
  ⟨parent.push (UInt32.ofNat preIdx),
   hash32.push h,
   nsGroup.push ng,
   pinnedCid.push notFound32,
   assigned.push notFound32,
   isClassNm.push 0,
   isLeanNs.push 0,
   inertKind.push 0,
   canonKey.push key,
   compKind.push 2,
   strOff.push 0,
   strLen.push 0,
   strBuf,
   numVal.push numValIn,
   dedupHead.insert h63 (UInt32.ofNat newSlot),
   dedupNext.push oldHead,
   idMap⟩

/-- Bind external export ID `extId` to `Name.str pre seg` with exact canonical deduplication
and duplicate-rebind rejection (strict line-1 destructure → RC=1 in-place update!). -/
def bindStrGo (t : ExportNameTable) (extId preExtId : Nat) (seg : Array UInt8) :
    Nat → Bool × ExportNameTable
  | 0 =>
    let ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
         canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩ := t
    if idMap.getSlot extId != notFound32 then
      (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
               canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
    else
      let preSlot := idMap.getSlot preExtId
      if preSlot == notFound32 then
        (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                 canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
      else
        let preIdx := preSlot.toNat
        let h63 := strHash63 preIdx seg
        let oldHead := dedupHead.getRaw h63
        let hit := findExistingStrFields compKind parent strOff strLen dedupNext strBuf preSlot seg (parent.size + 1) oldHead
        if hit == fallbackSentinel32 then
          (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                   canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
        else if hit != notFound32 then
          let (okM, im') := idMap.insertSlot extId hit
          (okM, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                 canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, im'⟩)
        else
          let newSlot := parent.size
          let ph := hash32.getD preIdx (0x13579BDF : UInt32)
          let h := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 ph (0x2E : UInt32))
          let ng :=
            if isGeneratedComponent seg 0 seg.size then nsGroup.getD preIdx (1 : UInt32)
            else if Nat.beq preIdx 0 then hashToNsGroup23 h
            else hashToNsGroup23 ph
          let (pin, roleOpt, isCls, isLn, inert) := classifyStrNameFields canonKey isClassNm isLeanNs preIdx seg
          let key : Key .anon := match roleOpt with
            | some r => .role r
            | none => mkAnonIdKey h newSlot
          let sOff := strBuf.size
          let (okM, im') := idMap.insertSlot extId (UInt32.ofNat newSlot)
          (okM, ⟨parent.push (UInt32.ofNat preIdx),
                 hash32.push h,
                 nsGroup.push ng,
                 pinnedCid.push pin,
                 assigned.push notFound32,
                 isClassNm.push (if isCls then (1 : UInt8) else (0 : UInt8)),
                 isLeanNs.push (if isLn then (1 : UInt8) else (0 : UInt8)),
                 inertKind.push inert,
                 canonKey.push key,
                 compKind.push 1,
                 strOff.push (UInt32.ofNat sOff),
                 strLen.push (UInt32.ofNat seg.size),
                 appendU8ArrLoop seg seg.size 0 strBuf,
                 numVal.push 0,
                 dedupHead.insert h63 (UInt32.ofNat newSlot),
                 dedupNext.push oldHead,
                 im'⟩)
  | r + 1 => bindStrGo t extId preExtId seg r

@[inline] def bindStr (t : ExportNameTable) (extId preExtId : Nat) (seg : Array UInt8) :
    Bool × ExportNameTable :=
  bindStrGo t extId preExtId seg 0

/-- Bind external export ID `extId` to `Name.num pre nv` with exact canonical deduplication
and duplicate-rebind rejection (strict line-1 destructure → RC=1 in-place update!). -/
def bindNumGo (t : ExportNameTable) (extId preExtId nv : Nat) :
    Nat → Bool × ExportNameTable
  | 0 =>
    let ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
         canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩ := t
    if idMap.getSlot extId != notFound32 then
      (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
               canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
    else
      let preSlot := idMap.getSlot preExtId
      if preSlot == notFound32 then
        (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                 canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
      else
        let preIdx := preSlot.toNat
        let h63 := numHash63 preIdx nv
        let oldHead := dedupHead.getRaw h63
        let hit := findExistingNumFields compKind parent dedupNext numVal preSlot nv (parent.size + 1) oldHead
        if hit == fallbackSentinel32 then
          (false, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                   canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, idMap⟩)
        else if hit != notFound32 then
          let (okM, im') := idMap.insertSlot extId hit
          (okM, ⟨parent, hash32, nsGroup, pinnedCid, assigned, isClassNm, isLeanNs, inertKind,
                 canonKey, compKind, strOff, strLen, strBuf, numVal, dedupHead, dedupNext, im'⟩)
        else
          let newSlot := parent.size
          let ph := hash32.getD preIdx (0x13579BDF : UInt32)
          let h := mixHash32 ph (UInt32.ofNat nv)
          let ng := nsGroup.getD preIdx (1 : UInt32)
          let key := mkAnonIdKey h newSlot
          let (okM, im') := idMap.insertSlot extId (UInt32.ofNat newSlot)
          (okM, ⟨parent.push (UInt32.ofNat preIdx),
                 hash32.push h,
                 nsGroup.push ng,
                 pinnedCid.push notFound32,
                 assigned.push notFound32,
                 isClassNm.push 0,
                 isLeanNs.push 0,
                 inertKind.push 0,
                 canonKey.push key,
                 compKind.push 2,
                 strOff.push 0,
                 strLen.push 0,
                 strBuf,
                 numVal.push nv,
                 dedupHead.insert h63 (UInt32.ofNat newSlot),
                 dedupNext.push oldHead,
                 im'⟩)
  | r + 1 => bindNumGo t extId preExtId nv r

@[inline] def bindNum (t : ExportNameTable) (extId preExtId nv : Nat) :
    Bool × ExportNameTable :=
  bindNumGo t extId preExtId nv 0

@[inline] def keyOfSlot (t : ExportNameTable) (slot : Nat) : Key .anon :=
  t.canonKey.getD slot (.id conIxZeroAddr)

@[inline] def keyOfName (t : ExportNameTable) (nameIdx : Nat) (_cid : ConstId) : Key .anon :=
  t.keyOfSlot nameIdx

/-- Check if canonical name slot `recSlot` is `Name.str parentSlot "rec"`. -/
def isRecOfSlot (t : ExportNameTable) (recSlot parentSlot : UInt32) : Bool :=
  let ri := recSlot.toNat
  t.compKind.getD ri 0 == (1 : UInt8) &&
  t.parent.getD ri notFound32 == parentSlot &&
  eqSliceKey t.strBuf (t.strOff.getD ri 0).toNat (t.strLen.getD ri 0).toNat nmRec

def pushDecDigitsRevLoop : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := UInt8.ofNat (0x30 + (n % 10))
    let q := n / 10
    let acc1 := acc.push d
    if Nat.beq q 0 then acc1 else pushDecDigitsRevLoop fuel q acc1

def appendRevU8Loop (src : Array UInt8) : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | n + 1, acc => appendRevU8Loop src n (acc.push (src.getD n 0))

/-- Check if canonical name slot `recSlot` is `Name.str parentSlot ("rec_" ++ dec(idx1))`. -/
def isAuxRecOfSlot (t : ExportNameTable) (recSlot parentSlot : UInt32) (idx1 : Nat) : Bool :=
  let ri := recSlot.toNat
  if t.compKind.getD ri 0 != (1 : UInt8) || t.parent.getD ri notFound32 != parentSlot then false
  else
    let digsRev := pushDecDigitsRevLoop 16 idx1 (emptyU8 8)
    let pat := appendRevU8Loop digsRev digsRev.size nmRecUnder
    eqSliceBytes t.strBuf (t.strOff.getD ri 0).toNat (t.strLen.getD ri 0).toNat pat

end ExportNameTable

/-! ## `ExportLevelTable` & `12 B/node` Lazy `ProofExportTable` (Sparse-ID Enabled) -/

/-- Direct dense-slot `Level` table with `ExportIdMap` for arbitrary external IDs
(`0 = zero`, `1 = succ`, `2 = max`, `3 = imax`, `4 = param(canonNameSlot)`). -/
structure ExportLevelTable where
  tag   : Array UInt32
  op0   : Array UInt32
  op1   : Array UInt32
  idMap : ExportIdMap
  deriving Inhabited

namespace ExportLevelTable

def empty (cap : Nat := 128) : ExportLevelTable :=
  { tag   := (envEmptyU32 cap).push 0
    op0   := (envEmptyU32 cap).push 0
    op1   := (envEmptyU32 cap).push 0
    idMap := ExportIdMap.singletonZero cap }

@[inline] def size (t : ExportLevelTable) : Nat := t.tag.size

def bindLevel (t : ExportLevelTable) (extId : Nat) (tg a b : UInt32) : Bool × ExportLevelTable :=
  if t.idMap.getSlot extId != notFound32 then (false, t)
  else
    let ⟨tag, op0, op1, idMap⟩ := t
    let slot := UInt32.ofNat tag.size
    let (okM, im') := idMap.insertSlot extId slot
    if !okM then (false, ⟨tag, op0, op1, im'⟩)
    else (true, ⟨tag.push (tg ||| (0 : UInt32)), op0.push (a ||| (0 : UInt32)), op1.push (b ||| (0 : UInt32)), im'⟩)

end ExportLevelTable

def proofPageShift : Nat := 18
def proofPageSize  : Nat := 262144
def proofPageMask  : Nat := 0x3FFFF

/-- One `2^18`-entry page of `ProofExportTable` (`≤ 2 MiB`/column even on `100M`-node corpora). -/
structure ProofExportPage where
  tag : Array UInt32
  op0 : Array UInt32
  op1 : Array UInt32
  deriving Inhabited

namespace ProofExportPage

def empty (cap : Nat := 256) : ProofExportPage :=
  { tag := envEmptyU32 cap
    op0 := envEmptyU32 cap
    op1 := envEmptyU32 cap }

@[inline] def push (pg : ProofExportPage) (tg a b : UInt32) : ProofExportPage :=
  let ⟨t, x0, x1⟩ := pg
  ⟨t.push (tg ||| (0 : UInt32)), x0.push (a ||| (0 : UInt32)), x1.push (b ||| (0 : UInt32))⟩

end ProofExportPage

/-- Compact paged **`12 B/node`** read-only lazy `ProofExportTable` (`tag`, `op0`, `op1`)
holding every `{"ie":idx,...}` expression record in dense topological order (children already
resolved to dense slots `< self`, mapped from arbitrary external IDs via paged `idMap`).

Tags: `0=bvar`, `1=sort`, `2=const`, `3=app`, `4=lam`, `5=forallE`, `6=letE`,
`7=proj`, `8=natVal`, `9=strVal`, `10=mdata(alias)`, `11=byteArrayVal(decline)`. -/
structure ProofExportTable where
  pages     : Array ProofExportPage
  emptyPg   : ProofExportPage
  totalSize : Nat
  extra0    : Array UInt32   -- letE: valSlot; proj: subSlot
  extra1    : Array UInt32   -- letE: bodySlot; proj: structNameSlot
  lvlArgs   : Array UInt32   -- flat list of dense level slots for `const`
  natPool   : Array Nat
  strOff    : Array UInt32
  strLen    : Array UInt32
  strBytes  : Array UInt8
  idMap     : ExportIdMap
  deriving Inhabited

namespace ProofExportTable

def empty (cap : Nat := 256) : ProofExportTable :=
  let c := natMin cap proofPageSize
  { pages     := (Array.emptyWithCapacity 16).push (ProofExportPage.empty c)
    emptyPg   := ProofExportPage.empty 0
    totalSize := 0
    extra0    := envEmptyU32 32
    extra1    := envEmptyU32 32
    lvlArgs   := envEmptyU32 64
    natPool   := envEmptyNat 16 cap
    strOff    := envEmptyU32 16
    strLen    := envEmptyU32 16
    strBytes  := envEmptyU8 64
    idMap     := ExportIdMap.empty c }

@[inline] def size (t : ProofExportTable) : Nat := t.totalSize

def readFieldGo (t : ProofExportTable) (idx fld : Nat) : Nat → UInt32
  | 0 =>
    let pg := t.pages.getD (idx >>> proofPageShift) t.emptyPg
    let off := idx &&& proofPageMask
    let v :=
      if Nat.beq fld 0 then pg.tag.getD off (0 : UInt32)
      else if Nat.beq fld 1 then pg.op0.getD off (0 : UInt32)
      else pg.op1.getD off (0 : UInt32)
    v ||| (0 : UInt32)
  | r + 1 => readFieldGo t idx fld r

@[inline] def tagAt (t : ProofExportTable) (idx : Nat) : UInt32 := readFieldGo t idx 0 0
@[inline] def op0At (t : ProofExportTable) (idx : Nat) : UInt32 := readFieldGo t idx 1 0
@[inline] def op1At (t : ProofExportTable) (idx : Nat) : UInt32 := readFieldGo t idx 2 0

def bindNodeGo (t : ProofExportTable) (extId : Nat) (tg a b : UInt32) : Nat → Bool × ProofExportTable
  | 0 =>
    if t.idMap.getSlot extId != notFound32 then (false, t)
    else
      let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := t
      let slot := UInt32.ofNat totalSize
      let (okM, im') := idMap.insertSlot extId slot
      if !okM then
        (false, ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, im'⟩)
      else
        let pgIdx := totalSize >>> proofPageShift
        let pages' :=
          if Nat.blt pgIdx pages.size then
            let pg := pages.getD pgIdx emptyPg
            let cleared := pages.setIfInBounds pgIdx emptyPg
            cleared.setIfInBounds pgIdx (pg.push tg a b)
          else
            pages.push ((ProofExportPage.empty 1024).push tg a b)
        (true, ⟨pages', emptyPg, totalSize + 1, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, im'⟩)
  | r + 1 => bindNodeGo t extId tg a b r

@[inline] def bindNode (t : ProofExportTable) (extId : Nat) (tg a b : UInt32) : Bool × ProofExportTable :=
  bindNodeGo t extId tg a b 0

end ProofExportTable

/-! ## O(DAG) Memoized Materialization to `Ix.Kernel.{Level, Expr, HExpr}` & `ConIxEnv` -/

def exportBytesToListLoop (bs : Array UInt8) (off len : Nat) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble len i then acc.reverse
    else exportBytesToListLoop bs off len rem (i + 1) (bs.getD (off + i) 0 :: acc)

def exportNatsToCharsLoop : List Nat → List Char → List Char
  | [], acc => acc.reverse
  | cp :: rest, acc => exportNatsToCharsLoop rest (Char.ofNat cp :: acc)

def exportStrSliceToString (bs : Array UInt8) (off len : Nat) : String :=
  let bl := exportBytesToListLoop bs off len len 0 []
  String.ofList (exportNatsToCharsLoop (utf8DecodeNatBytes bl) [])

/-- Find canonical name slot `nameSlot` inside level-param mapping `(lpNames, lpNums)`.
Returns `notFound32` if undeclared! -/
def findLvlParamNumLoop (lpNames lpNums : Array UInt32) (nameSlot : UInt32) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble lpNames.size i then notFound32
    else if lpNames.getD i notFound32 == nameSlot then lpNums.getD i (UInt32.ofNat i)
    else findLvlParamNumLoop lpNames lpNums nameSlot rem (i + 1)

def u32ArrNodupLoop (arr : Array UInt32) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble arr.size i then true
    else
      let v := arr.getD i 0
      let rec chk : Nat → Nat → Bool
        | 0, _ => true
        | r + 1, j =>
          if Nat.ble arr.size j then true
          else if arr.getD j 0 == v then false
          else chk r (j + 1)
      if chk (arr.size - (i + 1)) (i + 1) then u32ArrNodupLoop arr rem (i + 1)
      else false

def u32ArrToNatListLoop (arr : Array UInt32) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then acc.reverse
    else u32ArrToNatListLoop arr rem (i + 1) ((arr.getD i 0).toNat :: acc)

/-- Materialize dense level slot `idx` into `Ix.Kernel.Level` under `(lpNames, lpNums)`.
Returns `(status, lvl)` where `0 = ok`, `1 = reject`. -/
def matExportLvlToKernel (lvls : ExportLevelTable) (lpNames lpNums : Array UInt32) :
    Nat → Nat → UInt32 × Level
  | 0, _ => (arenaReject, .zero)
  | fuel + 1, idx =>
    if !Nat.blt idx lvls.size then (arenaReject, .zero)
    else
      let tg := lvls.tag.getD idx 0
      let a0 := (lvls.op0.getD idx 0).toNat
      let a1 := (lvls.op1.getD idx 0).toNat
      if tg == (0 : UInt32) then (arenaAccept, .zero)
      else if tg == (1 : UInt32) then
        let (st, u) := matExportLvlToKernel lvls lpNames lpNums fuel a0
        (st, .succ u)
      else if tg == (2 : UInt32) then
        let (st1, u) := matExportLvlToKernel lvls lpNames lpNums fuel a0
        if st1 != arenaAccept then (st1, .zero)
        else
          let (st2, v) := matExportLvlToKernel lvls lpNames lpNums fuel a1
          (st2, .max u v)
      else if tg == (3 : UInt32) then
        let (st1, u) := matExportLvlToKernel lvls lpNames lpNums fuel a0
        if st1 != arenaAccept then (st1, .zero)
        else
          let (st2, v) := matExportLvlToKernel lvls lpNames lpNums fuel a1
          (st2, .imax u v)
      else if tg == (4 : UInt32) then
        let pNum := findLvlParamNumLoop lpNames lpNums (UInt32.ofNat a0) lpNames.size 0
        if pNum == notFound32 then (arenaReject, .zero)
        else (arenaAccept, .param pNum.toNat)
      else (arenaReject, .zero)

/-- O(DAG)-memoized simultaneous builder `ProofExportTable[idx] → (Expr .anon × HExpr .anon)`.
Returns `(status, memoIdxMap, exprVals, hexprVals, expr, hexpr)` where
`status = 0` (ok), `1` (reject), or `2` (decline: inert constant or `byteArrayVal`)! -/
structure EHMemo where
  map    : EnvHashMap64
  exprs  : Array (Expr .anon)
  hexprs : Array (HExpr .anon)
  deriving Inhabited

def EHMemo.empty (cap : Nat := 64) : EHMemo :=
  { map    := EnvHashMap64.empty cap
    exprs  := Array.emptyWithCapacity cap
    hexprs := Array.emptyWithCapacity cap }

def inertBitOfKey : Key .anon → UInt32
  | .role r =>
    let i := r.toIdx
    if Nat.beq i 58 then 1
    else if Nat.beq i 103 then 2
    else if Nat.beq i 104 then 4
    else if Nat.beq i 105 then 8
    else if Nat.beq i 106 then 16
    else if Nat.beq i 107 then 32
    else 0
  | _ => 0

def exportEhMemoStore (k63 : UInt64) (m : EHMemo) (e : Expr .anon) (h : HExpr .anon) :
    UInt32 × EHMemo × Expr .anon × HExpr .anon :=
  let ⟨mp, es, hs⟩ := m
  let slot := UInt32.ofNat es.size
  let m' : EHMemo := ⟨mp.insert k63 slot, es.push e, hs.push h⟩
  (arenaAccept, m', e, h)

def matExportExprEHLeaf (names : ExportNameTable) (lvls : ExportLevelTable)
    (pt : ProofExportTable) (lpNames lpNums : Array UInt32) (inertMask : UInt32)
    (k63 : UInt64) (tg a0 a1 : UInt32) (memo : EHMemo) :
    UInt32 × EHMemo × Expr .anon × HExpr .anon :=
  if tg == (0 : UInt32) then
    exportEhMemoStore k63 memo (.bvar a0.toNat) (HExpr.mkBVar a0.toNat)
  else if tg == (1 : UInt32) then
    let (stU, u) := matExportLvlToKernel lvls lpNames lpNums 128 a0.toNat
    if stU != arenaAccept then (stU, memo, .sort .zero, HExpr.mkSort .zero)
    else exportEhMemoStore k63 memo (.sort u) (HExpr.mkSort u)
  else if tg == (2 : UInt32) then
    let key := names.keyOfSlot a0.toNat
    if (inertMask &&& inertBitOfKey key) != (0 : UInt32) then
      (arenaDecline, memo, .sort .zero, HExpr.mkSort .zero)
    else
      let lSt := lvlSliceStart a1
      let lLn := lvlSliceLen a1
      let rec gatherUs : Nat → Nat → List Level → UInt32 × List Level
        | 0, _, acc => (arenaAccept, acc.reverse)
        | r + 1, j, acc =>
          let lid := (pt.lvlArgs.getD (lSt + j) 0).toNat
          let (stU, u) := matExportLvlToKernel lvls lpNames lpNums 128 lid
          if stU != arenaAccept then (stU, [])
          else gatherUs r (j + 1) (u :: acc)
      let (stUs, us) := gatherUs lLn 0 []
      if stUs != arenaAccept then (stUs, memo, .sort .zero, HExpr.mkSort .zero)
      else exportEhMemoStore k63 memo (.const key us) (HExpr.mkConst key us)
  else if tg == (8 : UInt32) then
    let v := pt.natPool.getD a0.toNat 0
    exportEhMemoStore k63 memo (.lit (.natVal v)) (HExpr.mkLit (.natVal v))
  else
    let sOff := (pt.strOff.getD a0.toNat 0).toNat
    let sLen := (pt.strLen.getD a0.toNat 0).toNat
    let s := exportStrSliceToString pt.strBytes sOff sLen
    exportEhMemoStore k63 memo (.lit (.strVal s)) (HExpr.mkLit (.strVal s))

def matExportExprToEHGo (names : ExportNameTable) (lvls : ExportLevelTable)
    (pt : ProofExportTable) (lpNames lpNums : Array UInt32) (inertMask : UInt32) :
    Nat → Nat → EHMemo → UInt32 × EHMemo × Expr .anon × HExpr .anon
  | 0, _, memo => (arenaDecline, memo, .sort .zero, HExpr.mkSort .zero)
  | fuel + 1, idx, memo =>
    if !Nat.blt idx pt.size then (arenaReject, memo, .sort .zero, HExpr.mkSort .zero)
    else
      let k63 : UInt64 := UInt64.ofNat (idx + 1)
      let hit := memo.map.getRaw k63
      if hit != notFound32 then
        let hi := hit.toNat
        (arenaAccept, memo, memo.exprs.getD hi (.sort .zero), memo.hexprs.getD hi (HExpr.mkSort .zero))
      else
        let tg := pt.tagAt idx
        let a0 := pt.op0At idx
        let a1 := pt.op1At idx
        if tg == (0 : UInt32) || tg == (1 : UInt32) || tg == (2 : UInt32) ||
           tg == (8 : UInt32) || tg == (9 : UInt32) then
          matExportExprEHLeaf names lvls pt lpNames lpNums inertMask k63 tg a0 a1 memo
        else if tg == (3 : UInt32) || tg == (4 : UInt32) || tg == (5 : UInt32) then
          let (st1, m1, e1, h1) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, m2, e2, h2) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a1.toNat m1
            if st2 != arenaAccept then (st2, m2, .sort .zero, HExpr.mkSort .zero)
            else if tg == (3 : UInt32) then
              exportEhMemoStore k63 m2 (.app e1 e2) (HExpr.mkApp h1 h2)
            else if tg == (4 : UInt32) then
              exportEhMemoStore k63 m2 (.lam e1 e2 { pw := .never }) (HExpr.mkLam h1 h2 { pw := .never })
            else
              exportEhMemoStore k63 m2 (.forallE e1 e2 { pw := .never }) (HExpr.mkForallE h1 h2 { pw := .never })
        else if tg == (6 : UInt32) then
          let valIdx := (pt.extra0.getD a1.toNat 0).toNat
          let bodyIdx := (pt.extra1.getD a1.toNat 0).toNat
          let (st1, m1, et, ht) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, m2, ev, hv) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel valIdx m1
            if st2 != arenaAccept then (st2, m2, .sort .zero, HExpr.mkSort .zero)
            else
              let (st3, m3, eb, hb) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel bodyIdx m2
              if st3 != arenaAccept then (st3, m3, .sort .zero, HExpr.mkSort .zero)
              else exportEhMemoStore k63 m3 (.letE et ev eb { nonDep := false }) (HExpr.mkLetE ht hv hb { nonDep := false })
        else if tg == (7 : UInt32) then
          let subIdx := (pt.extra0.getD a1.toNat 0).toNat
          let sKey := names.keyOfSlot (pt.extra1.getD a1.toNat 0).toNat
          if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then
            (arenaDecline, memo, .sort .zero, HExpr.mkSort .zero)
          else
            let (st1, m1, es, hs) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel subIdx memo
            if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
            else exportEhMemoStore k63 m1 (.proj sKey a0.toNat es) (HExpr.mkProj sKey a0.toNat hs)
        else if tg == (10 : UInt32) then
          let (st1, m1, e, h) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else exportEhMemoStore k63 m1 e h
        else if tg == (11 : UInt32) then
          (arenaDecline, memo, .sort .zero, HExpr.mkSort .zero)
        else (arenaReject, memo, .sort .zero, HExpr.mkSort .zero)

def matExportExprToEH (names : ExportNameTable) (lvls : ExportLevelTable)
    (pt : ProofExportTable) (lpNames lpNums : Array UInt32) (inertMask : UInt32) (idx : Nat) :
    UInt32 × Expr .anon × HExpr .anon :=
  let (st, _, e, h) :=
    matExportExprToEHGo names lvls pt lpNames lpNums inertMask (pt.size + 64) idx (EHMemo.empty 32)
  (st, e, h)

/-! ## Interning Certified `Ix.Kernel.HExpr .anon` → `ConIxEnv` (`EnvExprSoA`, Node-Budgeted!) -/

def exportEnvInternBudget : Nat := 4096

def listIdxOfNat : List Nat → Nat → Nat → UInt32
  | [], _, _ => notFound32
  | x :: xs, target, i =>
    if Nat.beq x target then UInt32.ofNat i
    else listIdxOfNat xs target (i + 1)

/-- Intern `u : Level` into `EnvLevelSoA`, remapping every `Level.param p` to its dense
canonical index `indexOf p lps ∈ 0..lps.length - 1` (`ConIxEnv` canonical level order). -/
def internLevelRemapped (el : EnvLevelSoA) (lps : List Nat) : Level → EnvLevelSoA × LevelId
  | .zero => (el, (0 : UInt32))
  | .succ u =>
    let (el1, uId) := internLevelRemapped el lps u
    if isSentinel32 uId then (el1, uId) else el1.mkSucc uId
  | .max u v =>
    let (el1, uId) := internLevelRemapped el lps u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := internLevelRemapped el1 lps v
      if isSentinel32 vId then (el2, vId) else el2.mkMax uId vId
  | .imax u v =>
    let (el1, uId) := internLevelRemapped el lps u
    if isSentinel32 uId then (el1, uId)
    else
      let (el2, vId) := internLevelRemapped el1 lps v
      if isSentinel32 vId then (el2, vId) else el2.mkIMax uId vId
  | .param p =>
    let idx := listIdxOfNat lps p 0
    if idx == notFound32 then (el, fallbackSentinel32) else el.mkParam idx

/-- Encode `PropWhen` remapping level parameter IDs via `lps` into canonical `0..lps.length - 1`. -/
def encodePwCode8Remapped (lps : List Nat) (pw : Ix.Kernel.PropWhen) : UInt32 :=
  match pw.toList? with
  | none => pwCodeNever
  | some [] => pwCodeAlways
  | some [p] =>
    let idx := listIdxOfNat lps p 0
    if idx == notFound32 then pwCodeOverflow else pwCodeOfOne idx
  | some [p, q] =>
    let ip := listIdxOfNat lps p 0
    let iq := listIdxOfNat lps q 0
    if ip == notFound32 || iq == notFound32 then pwCodeOverflow
    else pwCodeOfTwo ip iq
  | some _ => pwCodeOverflow

/-- Node-budgeted interning into `ConIxEnv`: terminates in at most `budget` total nodes
(preventing exponential blowup on depth-60 DAG towers!), cleanly flagging overflowed
expressions with `ok = false` so Phase B checks their DAG-shared `HExpr` in `IxCK.Native`!
Remaps all `Level.param p` and `PropWhen` parameter indices via `lps` into canonical `0..lps.length - 1`! -/
def internKernelHExprToEnvGo (keyToCid : KeyTrie .anon ConstId) (lps : List Nat) :
    Nat → HExpr .anon → ConIxEnv → UInt32 → Nat → Bool × ConIxEnv × ExprId × UInt32 × Nat
  | 0, _, env, dm, _ => (false, env, nullHandle, dm, 0)
  | fuel + 1, e, env, dm, budget =>
    if Nat.beq budget 0 then (false, env, nullHandle, dm, 0)
    else
      let b0 := budget - 1
      match e with
      | .bvar _ _ i =>
        let (e1, id) := env.mkBVar (UInt32.ofNat i)
        (!isSentinel32 id, e1, id, dm, b0)
      | .fvar _ _ _ _ => (false, env, nullHandle, dm, b0)
      | .sort _ _ u =>
        let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
        let (l1, uid) := internLevelRemapped levels lps u
        let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
        if isSentinel32 uid then (false, env1, nullHandle, dm, b0)
        else
          let (e1, id) := env1.mkSort uid
          (!isSentinel32 id, e1, id, dm, b0)
      | .const _ _ k us =>
        match keyToCid.find? k with
        | none => (false, env, nullHandle, dm, b0)
        | some cid =>
          let rec gatherUs : List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
            | [], el, acc => (true, el, acc)
            | u :: rest, el, acc =>
              let (el1, uid) := internLevelRemapped el lps u
              if isSentinel32 uid then (false, el1, acc)
              else gatherUs rest el1 (acc.push uid)
          let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
          let dm' := u32Max dm (consts.maxDepKeyAt cid)
          let (okU, l1, uIds) := gatherUs us levels (emptyU32 us.length)
          let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
          if !okU then (false, env1, nullHandle, dm, b0)
          else
            let (e1, id) := env1.mkConst cid uIds
            (!isSentinel32 id, e1, id, dm', b0)
      | .app _ _ f a =>
        let (ok1, e1, fid, dm1, b1) := internKernelHExprToEnvGo keyToCid lps fuel f env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, aid, dm2, b2) := internKernelHExprToEnvGo keyToCid lps fuel a e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkApp fid aid
            (!isSentinel32 id, e3, id, dm2, b2)
      | .lam _ _ ty bd bm =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid lps fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, bid, dm2, b2) := internKernelHExprToEnvGo keyToCid lps fuel bd e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkLam tid bid (encodePwCode8Remapped lps bm.pw)
            (!isSentinel32 id, e3, id, dm2, b2)
      | .forallE _ _ ty bd bm =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid lps fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, bid, dm2, b2) := internKernelHExprToEnvGo keyToCid lps fuel bd e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkForallE tid bid (encodePwCode8Remapped lps bm.pw)
            (!isSentinel32 id, e3, id, dm2, b2)
      | .letE _ _ ty vl bd _ =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid lps fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, vid, dm2, b2) := internKernelHExprToEnvGo keyToCid lps fuel vl e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (ok3, e3, bid, dm3, b3) := internKernelHExprToEnvGo keyToCid lps fuel bd e2 dm2 b2
            if !ok3 then (false, e3, nullHandle, dm3, b3)
            else
              let (e4, id) := e3.mkLetE tid vid bid
              (!isSentinel32 id, e4, id, dm3, b3)
      | .lit _ _ (.natVal n) =>
        let (e1, id) := env.mkNatLit n
        (!isSentinel32 id, e1, id, dm, b0)
      | .lit _ _ (.strVal s) =>
        let (e1, id) := env.mkStrLit s.toUTF8.data
        (!isSentinel32 id, e1, id, dm, b0)
      | .proj _ _ sn i sub =>
        match keyToCid.find? sn with
        | none => (false, env, nullHandle, dm, b0)
        | some scid =>
          let (ok1, e1, sid, dm1, b1) := internKernelHExprToEnvGo keyToCid lps fuel sub env dm b0
          if !ok1 then (false, e1, nullHandle, dm1, b1)
          else
            let (e2, id) := e1.mkProj scid (UInt32.ofNat i) sid
            (!isSentinel32 id, e2, id, u32Max dm1 (e2.consts.maxDepKeyAt scid), b1)

@[inline] def internKernelHExprToEnv (keyToCid : KeyTrie .anon ConstId) (lps : List Nat)
    (fuel : Nat) (e : HExpr .anon) (env : ConIxEnv) (dm : UInt32) :
    Bool × ConIxEnv × ExprId × UInt32 :=
  let (ok, e1, id, dm1, _) :=
    internKernelHExprToEnvGo keyToCid lps (natMin fuel exportEnvInternBudget) e env dm exportEnvInternBudget
  (ok, e1, id, dm1)

/-! ## Phase-B Lazy Proof Decoder into `ScratchExprSoA` (O(DAG)-Memoized!) -/

def findLvlParamIdxLoop (lps : Array UInt32) (nameSlot : UInt32) : Nat → Nat → UInt32
  | 0, _ => notFound32
  | rem + 1, i =>
    if Nat.ble lps.size i then notFound32
    else if lps.getD i notFound32 == nameSlot then UInt32.ofNat i
    else findLvlParamIdxLoop lps nameSlot rem (i + 1)

def matExportLvlToScratch (lvls : ExportLevelTable) (lps : Array UInt32) (epoch : UInt32) :
    Nat → Nat → ConIxArena → UInt32 × ConIxArena × LevelId
  | 0, _, a => (1, a, 0)
  | fuel + 1, idx, a =>
    if !Nat.blt idx lvls.size then (3, a, 0)
    else
      let tg := lvls.tag.getD idx 0
      let a0 := (lvls.op0.getD idx 0).toNat
      let a1 := (lvls.op1.getD idx 0).toNat
      if tg == (0 : UInt32) then (0, a, 0)
      else if tg == (1 : UInt32) then
        let (st, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if st != (0 : UInt32) then (st, a1', 0)
        else
          let (a2, su) := a1'.mkLvlSucc u epoch
          (if isSentinel32 su then 1 else 0, a2, su)
      else if tg == (2 : UInt32) then
        let (st1, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if st1 != (0 : UInt32) then (st1, a1', 0)
        else
          let (st2, a2, v) := matExportLvlToScratch lvls lps epoch fuel a1 a1'
          if st2 != (0 : UInt32) then (st2, a2, 0)
          else
            let (a3, m) := a2.mkLvlMax u v epoch
            (if isSentinel32 m then 1 else 0, a3, m)
      else if tg == (3 : UInt32) then
        let (st1, a1', u) := matExportLvlToScratch lvls lps epoch fuel a0 a
        if st1 != (0 : UInt32) then (st1, a1', 0)
        else
          let (st2, a2, v) := matExportLvlToScratch lvls lps epoch fuel a1 a1'
          if st2 != (0 : UInt32) then (st2, a2, 0)
          else
            let (a3, m) := a2.mkLvlIMax u v epoch
            (if isSentinel32 m then 1 else 0, a3, m)
      else if tg == (4 : UInt32) then
        let pIdx := findLvlParamIdxLoop lps (UInt32.ofNat a0) lps.size 0
        if pIdx == notFound32 then (3, a, 0)
        else
          let (a1', u) := a.mkLvlParam pIdx epoch
          (if isSentinel32 u then 1 else 0, a1', u)
      else (3, a, 0)

def exportScratchFinish (idx : Nat) (epoch : UInt32) (a' : ConIxArena) (m' : EpochMap32)
    (id : ExprId) : UInt32 × ConIxArena × EpochMap32 × ExprId :=
  if isSentinel32 id then (1, a', m', nullHandle)
  else (0, a', m'.insert (UInt32.ofNat (idx + 1)) id 0 0 epoch, id)

def matExportExprScratchLeaf (names : ExportNameTable) (keyToCid : KeyTrie .anon ConstId)
    (lvls : ExportLevelTable) (pt : ProofExportTable) (lps : Array UInt32) (inertMask epoch : UInt32)
    (idx : Nat) (tg a0 a1 : UInt32) (a : ConIxArena) (memo : EpochMap32) :
    UInt32 × ConIxArena × EpochMap32 × ExprId :=
  if tg == (0 : UInt32) then
    let (a1', id) := a.mkBVar a0 epoch
    exportScratchFinish idx epoch a1' memo id
  else if tg == (1 : UInt32) then
    let (stU, a1', u) := matExportLvlToScratch lvls lps epoch 64 a0.toNat a
    if stU != (0 : UInt32) then (stU, a1', memo, nullHandle)
    else
      let (a2, id) := a1'.mkSort u epoch
      exportScratchFinish idx epoch a2 memo id
  else if tg == (2 : UInt32) then
    let key := names.keyOfSlot a0.toNat
    if (inertMask &&& inertBitOfKey key) != (0 : UInt32) then (2, a, memo, nullHandle)
    else
      match keyToCid.find? key with
      | none => (1, a, memo, nullHandle)
      | some cid =>
        let lSt := lvlSliceStart a1
        let lLn := lvlSliceLen a1
        let rec gatherUs : Nat → Nat → ConIxArena → Array LevelId → UInt32 × ConIxArena × Array LevelId
          | 0, _, ar, acc => (0, ar, acc)
          | r + 1, j, ar, acc =>
            let lid := (pt.lvlArgs.getD (lSt + j) 0).toNat
            let (stU, ar1, u) := matExportLvlToScratch lvls lps epoch 64 lid ar
            if stU != (0 : UInt32) then (stU, ar1, acc)
            else gatherUs r (j + 1) ar1 (acc.push u)
        let (stUs, a1', us) := gatherUs lLn 0 a (emptyU32 lLn)
        if stUs != (0 : UInt32) then (stUs, a1', memo, nullHandle)
        else
          let (a2, id) := a1'.mkConst cid us epoch
          exportScratchFinish idx epoch a2 memo id
  else if tg == (8 : UInt32) then
    let v := pt.natPool.getD a0.toNat 0
    let (a1', id) := a.mkNatLit v epoch
    exportScratchFinish idx epoch a1' memo id
  else
    let sOff := (pt.strOff.getD a0.toNat 0).toNat
    let sLen := (pt.strLen.getD a0.toNat 0).toNat
    let (a1', id) := a.mkStrLit (bsSliceU8 pt.strBytes sOff sLen) epoch
    exportScratchFinish idx epoch a1' memo id

/-- O(DAG)-memoized Phase-B lazy decoder into `ScratchExprSoA`.
Returns `(code, arena', memo', eid)` where:
* `0` = decoded cleanly into `ScratchExprSoA`
* `1` = scratch cap / fuel / `byteArrayVal` → fall back cleanly to direct `IxCK.Native` `HExpr`
* `2` = inert constant reference (`sorryAx` / compiler-trust) → `DECLINE` (`exit 2`)
* `3` = hard malformed / undeclared level param → `REJECT` (`exit 1`)! -/
def matExportExprToScratchMemo (names : ExportNameTable) (keyToCid : KeyTrie .anon ConstId)
    (lvls : ExportLevelTable) (pt : ProofExportTable) (lps : Array UInt32) (inertMask epoch : UInt32) :
    Nat → Nat → ConIxArena → EpochMap32 → UInt32 × ConIxArena × EpochMap32 × ExprId
  | 0, _, a, memo => (1, a, memo, nullHandle)
  | fuel + 1, idx, a, memo =>
    if !Nat.blt idx pt.size then (3, a, memo, nullHandle)
    else
      let hit := memo.getSessionRaw (UInt32.ofNat (idx + 1)) epoch
      if hit != notFound32 then (0, a, memo, hit)
      else
        let tg := pt.tagAt idx
        let a0 := pt.op0At idx
        let a1 := pt.op1At idx
        if tg == (0 : UInt32) || tg == (1 : UInt32) || tg == (2 : UInt32) ||
           tg == (8 : UInt32) || tg == (9 : UInt32) then
          matExportExprScratchLeaf names keyToCid lvls pt lps inertMask epoch idx tg a0 a1 a memo
        else if tg == (3 : UInt32) || tg == (4 : UInt32) || tg == (5 : UInt32) then
          let (st1, a1', m1, id1) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
          if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
          else
            let (st2, a2, m2, id2) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a1.toNat a1' m1
            if st2 != (0 : UInt32) then (st2, a2, m2, nullHandle)
            else
              let (a3, id) :=
                if tg == (3 : UInt32) then a2.mkApp id1 id2 epoch
                else if tg == (4 : UInt32) then a2.mkLam id1 id2 (inferScratchLamPwCode a2 id1 id2) epoch
                else a2.mkForallE id1 id2 (inferScratchBinderPwCode a2 id1 id2) epoch
              exportScratchFinish idx epoch a3 m2 id
        else if tg == (6 : UInt32) then
          let valIdx := (pt.extra0.getD a1.toNat 0).toNat
          let bodyIdx := (pt.extra1.getD a1.toNat 0).toNat
          let (st1, a1', m1, tid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
          if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
          else
            let (st2, a2, m2, vid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel valIdx a1' m1
            if st2 != (0 : UInt32) then (st2, a2, m2, nullHandle)
            else
              let (st3, a3, m3, bid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel bodyIdx a2 m2
              if st3 != (0 : UInt32) then (st3, a3, m3, nullHandle)
              else
                let (a4, id) := a3.mkLetE tid vid bid epoch
                exportScratchFinish idx epoch a4 m3 id
        else if tg == (7 : UInt32) then
          let subIdx := (pt.extra0.getD a1.toNat 0).toNat
          let sKey := names.keyOfSlot (pt.extra1.getD a1.toNat 0).toNat
          if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then (2, a, memo, nullHandle)
          else
            match keyToCid.find? sKey with
            | none => (1, a, memo, nullHandle)
            | some scid =>
              let (st1, a1', m1, sid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel subIdx a memo
              if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
              else
                let (a2, id) := a1'.mkProj scid a0 sid epoch
                exportScratchFinish idx epoch a2 m1 id
        else if tg == (10 : UInt32) then
          matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
        else if tg == (11 : UInt32) then (2, a, memo, nullHandle)
        else (3, a, memo, nullHandle)

/-! ## NDJSON Ingestion State (Synchronized `ConIxEnv` + Verified `IxCK.Native` Phase A!) -/

/-- Zero-allocation lightweight empty `FinalHEnv .anon` for failed/uninitialized descriptors. -/
def emptyFinalHEnv0 : FinalHEnv .anon :=
  { roles := #[], table := ⟨#[], #[], #[], #[], 0, 0, 0⟩,
    hasNat := false, hasStr := false, hasPUnit := false, natOps := false }

structure ExportLoadState where
  status        : UInt32
  hasMeta       : Bool
  allowAxioms   : Bool
  phaseADeclined : Bool
  inertDeclMask : UInt32
  nextUserCid   : UInt32
  declSeq       : UInt32
  curCaps       : UInt32
  natOpCount    : UInt32
  natOpBits     : UInt32
  names         : ExportNameTable
  levels        : ExportLevelTable
  proofTbl      : ProofExportTable
  env           : ConIxEnv
  -- Verified `IxCK.Kernel.Checker.Native` Phase-A state (exact slot lockstep: `declSeq == nativeLimit`)
  nativeCtx     : FinalHEnv .anon
  nativeLimit   : Nat
  nativeTrie    : FinalTrie .anon
  nativeCache   : CheckCache .anon
  nativeLC      : LiftCache .anon
  nativeUC      : UnliftCache .anon
  keyToCid      : KeyTrie .anon ConstId
  taskNs        : Array UInt32
  taskLpsOff    : Array UInt32
  taskLpsLen    : Array UInt32
  taskLpsPool   : Array UInt32
  taskInertMask : Array UInt32
  taskTyH       : Array (HExpr .anon)
  taskValH      : Array (HExpr .anon)
  perm          : Array UInt32
  streamRecv    : Nat

/-- Cold lightweight failure `ExportLoadState` (zero live `st` references → strict RC=1
in-place mutations across all Phase-A hot loops, zero `CheckCache`/`FinalHEnv` allocation!). -/
@[noinline] def mkFailExportState (code : UInt32) : ExportLoadState :=
  { status         := code
    hasMeta        := false
    allowAxioms    := false
    phaseADeclined := false
    inertDeclMask  := 0
    nextUserCid    := cidFirstUser
    declSeq        := 0
    curCaps        := 0
    natOpCount     := 0
    natOpBits      := 0
    names          := default
    levels         := default
    proofTbl       := default
    env            := default
    nativeCtx      := emptyFinalHEnv0
    nativeLimit    := 0
    nativeTrie     := KeyTrie.empty
    nativeCache    := CheckCache.empty 8 8 8 8
    nativeLC       := LiftCache.empty 16
    nativeUC       := UnliftCache.empty 16
    keyToCid       := KeyTrie.empty
    taskNs         := #[]
    taskLpsOff     := #[]
    taskLpsLen     := #[]
    taskLpsPool    := #[]
    taskInertMask  := #[]
    taskTyH        := #[]
    taskValH       := #[]
    perm           := #[]
    streamRecv     := 0 }

def failExportReject  : ExportLoadState := mkFailExportState arenaReject
def failExportDecline : ExportLoadState := mkFailExportState arenaDecline

/-- Centralized 30-field `ExportLoadState` linear-RC update helpers (avoiding RC=2 struct
copies AND keeping `DictSpec` ANF compact across all callers). -/
def rejectSt (_st : ExportLoadState) : ExportLoadState := failExportReject
def declineSt (_st : ExportLoadState) : ExportLoadState := failExportDecline
def setStStatus (st : ExportLoadState) (s : UInt32) : ExportLoadState :=
  if s == arenaReject then failExportReject
  else if s == arenaDecline then failExportDecline
  else
    let ⟨_, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
     tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStNames (st : ExportLoadState) (ntIn : ExportNameTable) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, _, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, ntIn, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStLevels (st : ExportLoadState) (lvIn : ExportLevelTable) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, _, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lvIn, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStProofTbl (st : ExportLoadState) (ptIn : ProofExportTable) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, _, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, ptIn, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStEnv (st : ExportLoadState) (evIn : ConIxEnv) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, _, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, evIn, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStHasMeta (st : ExportLoadState) : ExportLoadState :=
  let ⟨s, _, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, true, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
def setStStreamRecv (st : ExportLoadState) (srIn : Nat) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, _⟩ := st
  ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, srIn⟩

/-- Linear-RC `names.bindStr` update on `ExportLoadState` (zero RC=2 array copies + ANF barrier). -/
def bindNameStrStGo (st : ExportLoadState) (extId preExt : Nat) (seg : Array UInt8) :
    Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let (ok, nms') := nms.bindStr extId preExt seg
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms', lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindNameStrStGo st extId preExt seg r

@[inline] def bindNameStrSt (st : ExportLoadState) (extId preExt : Nat) (seg : Array UInt8) :
    ExportLoadState :=
  bindNameStrStGo st extId preExt seg 0

/-- Linear-RC `names.bindNum` update on `ExportLoadState` (zero RC=2 array copies + ANF barrier). -/
def bindNameNumStGo (st : ExportLoadState) (extId preExt nv : Nat) : Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let (ok, nms') := nms.bindNum extId preExt nv
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms', lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindNameNumStGo st extId preExt nv r

@[inline] def bindNameNumSt (st : ExportLoadState) (extId preExt nv : Nat) : ExportLoadState :=
  bindNameNumStGo st extId preExt nv 0

/-- Linear-RC `levels.bindLevel` update on `ExportLoadState` (zero RC=2 array copies + ANF barrier). -/
def bindLevelStGo (st : ExportLoadState) (extId : Nat) (tg a b : UInt32) : Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let (ok, lv') := lv.bindLevel extId tg a b
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv', pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindLevelStGo st extId tg a b r

@[inline] def bindLevelSt (st : ExportLoadState) (extId : Nat) (tg a b : UInt32) : ExportLoadState :=
  bindLevelStGo st extId tg a b 0

/-- Linear-RC `proofTbl.bindNode` update on `ExportLoadState` (zero RC=2 array copies + ANF barrier). -/
def bindExprNodeStGo (st : ExportLoadState) (extId : Nat) (tg a b : UInt32) : Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let (ok, pt') := pt.bindNode extId tg a b
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt', ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindExprNodeStGo st extId tg a b r

@[inline] def bindExprNodeSt (st : ExportLoadState) (extId : Nat) (tg a b : UInt32) : ExportLoadState :=
  bindExprNodeStGo st extId tg a b 0

/-- Linear-RC `const` expr node bind (appends `us` into `proofTbl.lvlArgs` in-place + ANF barrier). -/
def bindExprConstStGo (st : ExportLoadState) (extId : Nat) (nmSl : UInt32) (us : Array UInt32) :
    Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let lSt := pt.lvlArgs.size
    let sl := packLvlSlice lSt us.size
    if isSentinel32 sl then failExportDecline
    else
      let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := pt
      let pt1 : ProofExportTable :=
        ⟨pages, emptyPg, totalSize, extra0, extra1, appendU32SliceLoop us us.size 0 lvlArgs,
         natPool, strOff, strLen, strBytes, idMap⟩
      let (ok, pt2) := pt1.bindNode extId 2 nmSl sl
      if ok then
        ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt2, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
      else failExportReject
  | r + 1 => bindExprConstStGo st extId nmSl us r

@[inline] def bindExprConstSt (st : ExportLoadState) (extId : Nat) (nmSl : UInt32) (us : Array UInt32) :
    ExportLoadState :=
  bindExprConstStGo st extId nmSl us 0

/-- Linear-RC `letE` expr node bind (pushes `extra0`/`extra1` in-place + ANF barrier). -/
def bindExprLetStGo (st : ExportLoadState) (extId : Nat) (tySl vlSl bdSl : UInt32) :
    Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let exIdx := pt.extra0.size
    let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := pt
    let pt1 : ProofExportTable :=
      ⟨pages, emptyPg, totalSize, extra0.push vlSl, extra1.push bdSl, lvlArgs,
       natPool, strOff, strLen, strBytes, idMap⟩
    let (ok, pt2) := pt1.bindNode extId 6 tySl (UInt32.ofNat exIdx)
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt2, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindExprLetStGo st extId tySl vlSl bdSl r

@[inline] def bindExprLetSt (st : ExportLoadState) (extId : Nat) (tySl vlSl bdSl : UInt32) :
    ExportLoadState :=
  bindExprLetStGo st extId tySl vlSl bdSl 0

/-- Linear-RC `proj` expr node bind (pushes `extra0`/`extra1` in-place + ANF barrier). -/
def bindExprProjStGo (st : ExportLoadState) (extId : Nat) (tnmSl fIdx32 subSl : UInt32) :
    Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let exIdx := pt.extra0.size
    let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := pt
    let pt1 : ProofExportTable :=
      ⟨pages, emptyPg, totalSize, extra0.push subSl, extra1.push tnmSl, lvlArgs,
       natPool, strOff, strLen, strBytes, idMap⟩
    let (ok, pt2) := pt1.bindNode extId 7 fIdx32 (UInt32.ofNat exIdx)
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt2, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindExprProjStGo st extId tnmSl fIdx32 subSl r

@[inline] def bindExprProjSt (st : ExportLoadState) (extId : Nat) (tnmSl fIdx32 subSl : UInt32) :
    ExportLoadState :=
  bindExprProjStGo st extId tnmSl fIdx32 subSl 0

/-- Linear-RC `natVal` expr node bind (pushes `natPool` in-place + ANF barrier). -/
def bindExprNatStGo (st : ExportLoadState) (extId : Nat) (v : Nat) : Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let pIdx := pt.natPool.size
    let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := pt
    let pt1 : ProofExportTable :=
      ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool.push v, strOff, strLen, strBytes, idMap⟩
    let (ok, pt2) := pt1.bindNode extId 8 (UInt32.ofNat pIdx) 0
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt2, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindExprNatStGo st extId v r

@[inline] def bindExprNatSt (st : ExportLoadState) (extId : Nat) (v : Nat) : ExportLoadState :=
  bindExprNatStGo st extId v 0

/-- Linear-RC `strVal` expr node bind (appends `strOff`/`strLen`/`strBytes` in-place + ANF barrier). -/
def bindExprStrStGo (st : ExportLoadState) (extId : Nat) (sb : Array UInt8) : Nat → ExportLoadState
  | 0 =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    let sIdx := pt.strOff.size
    let sOff := pt.strBytes.size
    let ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool, strOff, strLen, strBytes, idMap⟩ := pt
    let pt1 : ProofExportTable :=
      ⟨pages, emptyPg, totalSize, extra0, extra1, lvlArgs, natPool,
       strOff.push (UInt32.ofNat sOff), strLen.push (UInt32.ofNat sb.size),
       appendU8ArrLoop sb sb.size 0 strBytes, idMap⟩
    let (ok, pt2) := pt1.bindNode extId 9 (UInt32.ofNat sIdx) 0
    if ok then
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt2, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    else failExportReject
  | r + 1 => bindExprStrStGo st extId sb r

@[inline] def bindExprStrSt (st : ExportLoadState) (extId : Nat) (sb : Array UInt8) : ExportLoadState :=
  bindExprStrStGo st extId sb 0

/-- Single centralized factory for `ExportLoadState` (avoids duplicating heavy `.empty`
initializers into `Inhabited` defaults and every error return path). -/
def ExportLoadState.mkInitBody (allowAxioms : Bool) (small : Bool := false) :
    ExportLoadState :=
  let c1 := if small then 16 else 256
  let c2 := if small then 16 else 128
  let c3 := if small then 32 else 256
  let cT := if small then 8 else 64
  { status         := arenaAccept
    hasMeta        := false
    allowAxioms    := allowAxioms
    phaseADeclined := false
    inertDeclMask  := 0
    nextUserCid    := cidFirstUser
    declSeq        := 0
    curCaps        := 0
    natOpCount     := 0
    natOpBits      := 0
    names          := ExportNameTable.empty c1
    levels         := ExportLevelTable.empty c2
    proofTbl       := ProofExportTable.empty c1
    env            := ConIxEnv.empty c2 c3
    nativeCtx      := FinalHEnv.empty c1 true
    nativeLimit    := 0
    nativeTrie     := KeyTrie.empty
    nativeCache    :=
      if small then CheckCache.empty 16 16 16 16
      else CheckCache.empty 2048 4096 4096 1024
    nativeLC       := LiftCache.empty (if small then 16 else 1024)
    nativeUC       := UnliftCache.empty (if small then 16 else 1024)
    keyToCid       := KeyTrie.empty
    taskNs         := emptyU32 cT
    taskLpsOff     := emptyU32 cT
    taskLpsLen     := emptyU32 cT
    taskLpsPool    := emptyU32 cT
    taskInertMask  := emptyU32 cT
    taskTyH        := #[]
    taskValH       := #[]
    perm           := #[]
    streamRecv     := 0 }

def ExportLoadState.mkInitGo (allowAxioms small : Bool) : Nat → ExportLoadState
  | 0 => ExportLoadState.mkInitBody allowAxioms small
  | r + 1 => ExportLoadState.mkInitGo allowAxioms small r

@[inline] def ExportLoadState.mkInit (allowAxioms : Bool) (small : Bool := false) :
    ExportLoadState :=
  ExportLoadState.mkInitGo allowAxioms small 0

/-- Recompute monotone `curCaps` strictly from verified `nativeCtx` at `nativeLimit`
(anti-spoofing `F-016`: `capBitNat`/`capBitStr` ONLY flip on after structural certification!). -/
def refreshExportCaps (st : ExportLoadState) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, _, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  let hasNat   := nc.hasNat
  let hasStr   := nc.hasStr
  let hasPUnit := nc.hasPUnit
  let hasEq    := hOptIsEqA (nc.indexedFind? nl eqName)
  let hasQuot  := (nc.indexedFind? nl quotName).isSome
  let hasAnd   := (nc.indexedFind? nl (projTableName andName)).isSome
  let caps := packCapsSnap hasNat hasStr hasPUnit hasEq hasQuot hasAnd noc nob
  ⟨s, hm, aa, pd, im, nuc, ds, caps, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩

/-- Allocate (or retrieve) a `ConstId` for `key`, pinning roles `0..49` to their exact slots
(strict line-1 destructure → owned `st`, zero RC=2 field copies!). -/
def ensureCidForKey (st : ExportLoadState) (key : Key .anon) : ExportLoadState × ConstId :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  match ktc.find? key with
  | some cid =>
    (⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
      tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩, cid)
  | none =>
    let cidOpt : Option ConstId := match key with
      | .role r => roleToCid? r
      | _ => none
    let usePin : Bool := match cidOpt with
      | some pin => cmetaKind (ev.consts.meta0At pin) == ckindEmpty
      | none => false
    if usePin then
      let pin := match cidOpt with | some p => p | none => nuc
      (⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC,
        ktc.insert key pin, tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩, pin)
    else
      let cid := nuc
      (⟨s, hm, aa, pd, im, cid + (1 : UInt32), ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC,
        ktc.insert key cid, tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩, cid)

/-- Mirror one verified `ConstantInfo .anon` (already installed in `nativeCtx` at slot `slot`)
into `ConIxEnv` (`ConstSoA`, `RecRuleSoA`, `ProjTableSoA`, `IndCaps`) at `declLimit = slot - 1`! -/
def mirrorNativeConstToConIxEnv (st : ExportLoadState) (ci : ConstantInfo .anon)
    (declLim : UInt32) (ng : UInt32) : ExportLoadState :=
  match ci with
  | .projInfo tbl =>
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
    match ktc.find? tbl.structName with
    | none =>
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    | some sCid =>
      match ktc.find? tbl.ctor with
      | none =>
        ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
      | some cCid =>
        let ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩ := ev
        let (l1, sSortId) := internLevelRemapped el0 tbl.levelParams tbl.structSort
        let env0 : ConIxEnv := ⟨l1, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
        if isSentinel32 sSortId then
          ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, env0, nc, nl, nt, nca, nlc, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
        else
        let rec intBodies : Nat → Nat → ConIxEnv → Array ExprId → Bool × ConIxEnv × Array ExprId
          | 0, _, env, acc => (true, env, acc)
          | r + 1, i, env, acc =>
            if Nat.ble tbl.bodies.size i then (true, env, acc)
            else
              let bH := HExpr.ofExpr (tbl.bodies.getD i (.sort .zero))
              let (okB, env1, bid, _) := internKernelHExprToEnv ktc tbl.levelParams 8192 bH env 0
              if !okB then (false, env1, acc)
              else intBodies r (i + 1) env1 (acc.push bid)
        let (okB, env1, bodyIds) := intBodies tbl.bodies.size 0 env0 (emptyU32 tbl.bodies.size)
        if !okB then
          ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, env1, nc, nl, nt, nca, nlc, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
        else
          let rec intGuards : List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
            | [], el, acc => (true, el, acc)
            | g :: gs, el, acc =>
              let (el1, gid) := internLevelRemapped el tbl.levelParams g
              if isSentinel32 gid then (false, el1, acc)
              else intGuards gs el1 (acc.push gid)
          let ⟨el1, ex1, cs1, rr1, pt1, tk1, ck1, fl1⟩ := env1
          let (okG, l2, guardIds) := intGuards tbl.guards el1 (emptyU32 tbl.guards.length)
          if !okG then
            ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt,
             ⟨l2, ex1, cs1, rr1, pt1, tk1, ck1, fl1⟩, nc, nl, nt, nca, nlc, nucC, ktc,
             tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
          else
            let (pt', ptIdx) := pt1.pushTable sCid cCid
              (UInt32.ofNat tbl.levelParams.length) (UInt32.ofNat tbl.numParams)
              sSortId bodyIds guardIds
            let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs1
            let cs' : ConstSoA := ⟨m0, ty, val, a0, a1.setIfInBounds sCid.toNat ptIdx, dl, nLo, nHi, md, cp⟩
            ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt,
             ⟨l2, ex1, cs', rr1, pt', tk1, ck1, fl1⟩, nc, nl, nt, nca, nlc, nucC, ktc,
             tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
  | _ =>
    let cv := ci.toConstantVal
    let (st1, cid) := ensureCidForKey st cv.name
    let ⟨s, hm, aa, pd, im, nuc, ds, capsSnap, noc, nob, nms, lv, pt, ev0, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st1
    let hciOpt := nc.indexedFind? nl cv.name
    let tyH := match hciOpt with
      | some hci => hci.toConstantVal.type
      | none => HExpr.ofExpr cv.type
    let (okT, env1, tyId, dm1) := internKernelHExprToEnv ktc cv.levelParams 16384 tyH ev0 0
    let safeTyId := if okT then tyId else nullHandle
    let nLvls := UInt32.ofNat cv.levelParams.length
    let myKey := computeSchedKey declLim ng dm1
    let envFinal : ConIxEnv := match ci with
      | .indInfo _ caps =>
        let cBits : UInt32 :=
          (if caps.eta then indCapEta else 0) |||
          (if caps.unitlike then indCapUnitLike else 0) |||
          (if caps.ruleK then indCapRuleK else 0)
        installConstWithMasks env1 cid cv.name ckindInd hintOpaque false
          nLvls safeTyId nullHandle cBits 0 declLim myKey capsSnap
      | .ctorInfo _ nP nF =>
        let indCid := match hciOpt with
          | none => 0
          | some hci =>
            match hci with
            | .ctorInfo _ _ _ ikOpt _ =>
              match ikOpt with
              | some ik => (ktc.find? ik).getD 0
              | none => 0
            | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .recInfo _ _ _ _ _ | .projInfo _ => 0
        let a0 := packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)
        installConstWithMasks env1 cid cv.name ckindCtor hintOpaque false
          nLvls safeTyId nullHandle a0 indCid declLim myKey capsSnap
      | .recInfo _ mI rP _ =>
        let hRules : List (HRecRule .anon) := match hciOpt with
          | none => []
          | some hci =>
            match hci with
            | .recInfo _ _ _ rs _ => rs
            | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _ _ _ | .projInfo _ => []
        let rStart := UInt32.ofNat env1.recRules.size
        let rec pushRules : List (HRecRule .anon) → ConIxEnv → UInt32 → Bool × ConIxEnv × UInt32
          | [], env, cnt => (true, env, cnt)
          | rl :: rest, env, cnt =>
            match ktc.find? rl.ctor with
            | none => (false, env, cnt)
            | some cCid =>
              let (okR, env', rhsId, _) := internKernelHExprToEnv ktc cv.levelParams 16384 rl.rhs env 0
              if !okR then (false, env', cnt)
              else
                let fl : UInt32 :=
                  (match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
                  (if rl.k then rflagIsK else 0) |||
                  (if rl.eta then rflagIsEta else 0) |||
                  (if rl.paramsBlind then rflagParamsBlind else 0)
                let ⟨elR, exR, csR, rrR, ptR, tkR, ckR, flR⟩ := env'
                let (rr', _) := rrR.pushRule cCid (UInt32.ofNat rl.ctorParams)
                  (UInt32.ofNat rl.nfields) rhsId fl
                pushRules rest ⟨elR, exR, csR, rr', ptR, tkR, ckR, flR⟩ (cnt + (1 : UInt32))
        let (okRs, env2, rCnt) := pushRules hRules env1 0
        let a0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)
        let a1 := if okRs then packRecRulesSlice rStart rCnt else 0
        installConstWithMasks env2 cid cv.name ckindRec hintOpaque false
          nLvls safeTyId nullHandle a0 a1 declLim myKey capsSnap
      | .axiomInfo _ =>
        installConstWithMasks env1 cid cv.name ckindAxiom hintOpaque false
          nLvls safeTyId nullHandle 0 0 declLim myKey capsSnap
      | .defnInfo _ val hint =>
        let valH := match hciOpt with
          | none => HExpr.ofExpr val
          | some hci =>
            match hci with
            | .defnInfo _ vh _ => vh
            | .axiomInfo _ | .thmInfo _ _ | .indInfo _ _ | .ctorInfo _ _ _ _ _ | .recInfo _ _ _ _ _ | .projInfo _ => HExpr.ofExpr val
        let (okV, env2, valId, dm2) := internKernelHExprToEnv ktc cv.levelParams 16384 valH env1 dm1
        let safeValId := if okV then valId else nullHandle
        let (hKind, hHeight) := match hint with
          | .abbrev => (hintAbbrev, (0 : UInt32))
          | .regular h => (hintRegular, UInt32.ofNat h)
          | .opaque => (hintOpaque, (0 : UInt32))
        installConstWithMasks env2 cid cv.name ckindDefn hKind okV
          nLvls safeTyId safeValId hHeight 0 declLim (computeSchedKey declLim ng dm2) capsSnap
      | .thmInfo _ _ =>
        installConstWithMasks env1 cid cv.name ckindThm hintOpaque false
          nLvls safeTyId nullHandle 0 0 declLim myKey capsSnap
      | .projInfo _ => env1
    ⟨s, hm, aa, pd, im, nuc, ds, capsSnap, noc, nob, nms, lv, pt, envFinal, nc, nl, nt, nca, nlc, nucC, ktc,
     tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩

/-- Mirror a chronological list of verified constants into `ConIxEnv` starting at `startLim`,
incrementing `declSeq` in exact 1-to-1 lockstep with `nativeLimit`! -/
def mirrorNativeConstList (st : ExportLoadState) (cis : List (ConstantInfo .anon))
    (startLim : UInt32) (ng : UInt32) : ExportLoadState :=
  let rec preReg : List (ConstantInfo .anon) → ExportLoadState → ExportLoadState
    | [], s => s
    | .projInfo _ :: rest, s => preReg rest s
    | c :: rest, s =>
      let (s1, _) := ensureCidForKey s c.name
      preReg rest s1
  let st0 := preReg cis st
  let rec go : List (ConstantInfo .anon) → UInt32 → ExportLoadState → ExportLoadState
    | [], lim, s =>
      let ⟨st_, hm, aa, pd, im, nuc, _, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := s
      refreshExportCaps
        ⟨st_, hm, aa, pd, im, nuc, lim, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    | c :: rest, lim, s =>
      let s1 := mirrorNativeConstToConIxEnv s c lim ng
      go rest (lim + (1 : UInt32)) s1
  go cis startLim st0

/-! ## Canonical Byte-Template Fast Path + JSON Helpers -/

def extractNameSlotArrLoop (names : ExportNameTable) (elems : Array JVal) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble elems.size i then (true, acc)
    else
      match jValToNat? (elems.getD i .jNull) with
      | some extNm =>
        let sl := names.idMap.getSlot extNm
        if sl == notFound32 then (false, acc)
        else extractNameSlotArrLoop names elems rem (i + 1) (acc.push sl)
      | none => (false, acc)

def extractLevelSlotArrLoop (lvls : ExportLevelTable) (elems : Array JVal) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble elems.size i then (true, acc)
    else
      match jValToNat? (elems.getD i .jNull) with
      | some extLv =>
        let sl := lvls.idMap.getSlot extLv
        if sl == notFound32 then (false, acc)
        else extractLevelSlotArrLoop lvls elems rem (i + 1) (acc.push sl)
      | none => (false, acc)

/-! ## JSON Object Record Handlers (`meta`, `in`, `il`, `ie`) -/

/-- Fix #3: Accept any non-empty `exporter.name` (e.g. `"lean4export"`, `"con-leche-prelude"`,
`"hand-crafted"`), gating strictly on `format.version ∈ {"3.1.0", "3.2.0"}` when `format`
is present (`arenaDecline = 2` on unsupported format version!). -/
def processExportMeta (st : ExportLoadState) (body : JVal) : ExportLoadState :=
  match jValToObj? body with
  | some fs =>
    let expOk : Bool :=
      match jObjGet? fs kExporter with
      | none => true
      | some ev =>
        match jValToObj? ev with
        | some ef =>
          match jObjGet? ef kName with
          | none => true
          | some nv =>
            match jValToStr? nv with
            | some expName => Nat.blt 0 expName.size
            | none => false
        | none =>
          match jValToStr? ev with
          | some expName => Nat.blt 0 expName.size
          | none => false
    if !expOk then failExportReject
    else
      match jObjGet? fs kFormat with
      | none => setStHasMeta st
      | some fv =>
        match jValToObj? fv with
        | some ff =>
          match jObjGetStr? ff kVersion with
          | some fmtVer =>
            if eqBytesKey fmtVer kVer310 || eqBytesKey fmtVer kVer320 then
              setStHasMeta st
            else
              failExportDecline
          | none => failExportReject
        | none => failExportReject
  | none => failExportReject

def processExportNameObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !jObjKeysAllowedAndNodup fs #[kIn, kStr, kNum] then failExportReject
  else match jObjGetNat? fs kIn with
  | none => failExportReject
  | some extId =>
    let hasStr := (jObjGet? fs kStr).isSome
    let hasNum := (jObjGet? fs kNum).isSome
    if hasStr && !hasNum then
      match jObjGetObj? fs kStr with
      | none => failExportReject
      | some sf =>
        if !jObjKeysAllowedAndNodup sf #[kPre, kStr] then failExportReject
        else match jObjGetNat? sf kPre with
        | none => failExportReject
        | some preExt =>
          match jObjGetStr? sf kStr with
          | none => failExportReject
          | some seg => bindNameStrSt st extId preExt seg
    else if !hasStr && hasNum then
      match jObjGetObj? fs kNum with
      | none => failExportReject
      | some nf =>
        if !jObjKeysAllowedAndNodup nf #[kPre, kI] then failExportReject
        else match jObjGetNat? nf kPre with
        | none => failExportReject
        | some preExt =>
          match jObjGetNat? nf kI with
          | none => failExportReject
          | some nv => bindNameNumSt st extId preExt nv
    else failExportReject

def processExportLevelPair (st : ExportLoadState) (extId : Nat) (tag : UInt32) (arr : Array JVal) :
    ExportLoadState :=
  if !Nat.beq arr.size 2 then failExportReject
  else match jValToNat? (arr.getD 0 .jNull) with
  | none => failExportReject
  | some a =>
    match jValToNat? (arr.getD 1 .jNull) with
    | none => failExportReject
    | some b =>
      let aSl := st.levels.idMap.getSlot a
      let bSl := st.levels.idMap.getSlot b
      if aSl == notFound32 || bSl == notFound32 then failExportReject
      else bindLevelSt st extId tag aSl bSl

def processExportLevelObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !Nat.beq fs.size 2 || !jObjKeysAllowedAndNodup fs #[kIl, kSucc, kMax, kIMax, kParam] then
    failExportReject
  else match jObjGetNat? fs kIl with
  | none => failExportReject
  | some extId =>
    match jObjGetNat? fs kSucc with
    | some a =>
      let aSl := st.levels.idMap.getSlot a
      if aSl == notFound32 then failExportReject
      else bindLevelSt st extId 1 aSl 0
    | none =>
      match jObjGetArr? fs kMax with
      | some arr => processExportLevelPair st extId 2 arr
      | none =>
        match jObjGetArr? fs kIMax with
        | some arr => processExportLevelPair st extId 3 arr
        | none =>
          match jObjGetNat? fs kParam with
          | some nm =>
            let nmSl := st.names.idMap.getSlot nm
            if nmSl == notFound32 then failExportReject
            else bindLevelSt st extId 4 nmSl 0
          | none => failExportReject

def isValidHexByteStrLoop (bs : Array UInt8) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble bs.size i then true
    else
      let bn := (bs.getD i (0 : UInt8)).toNat
      let isLowerHex :=
        (Nat.ble 0x30 bn && Nat.ble bn 0x39) ||
        (Nat.ble 0x61 bn && Nat.ble bn 0x66)
      if !isLowerHex then false
      else isValidHexByteStrLoop bs rem (i + 1)

def processExportExprConst (st : ExportLoadState) (extId : Nat) (cf : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !jObjKeysAllowedAndNodup cf #[kName, kUs] then failExportReject
  else match jObjGetNat? cf kName with
  | none => failExportReject
  | some nm =>
    match jObjGetArr? cf kUs with
    | none => failExportReject
    | some usArr =>
      let nmSl := st.names.idMap.getSlot nm
      if nmSl == notFound32 then failExportReject
      else
        let (okU, us) := extractLevelSlotArrLoop st.levels usArr usArr.size 0 (emptyU32 usArr.size)
        if !okU then failExportReject
        else bindExprConstSt st extId nmSl us

def processExportExprBinder (st : ExportLoadState) (extId : Nat) (tagCode : UInt32)
    (bf : Array (Array UInt8 × JVal)) : ExportLoadState :=
  if !jObjKeysAllowedAndNodup bf #[kName, kType, kBody, kBinderInfo] then failExportReject
  else match jObjGetNat? bf kName with
  | none => failExportReject
  | some bnm =>
    match jObjGetNat? bf kType with
    | none => failExportReject
    | some ty =>
      match jObjGetNat? bf kBody with
      | none => failExportReject
      | some bd =>
        match jObjGetStr? bf kBinderInfo with
        | none => failExportReject
        | some _ =>
          let nmSl := st.names.idMap.getSlot bnm
          let tySl := st.proofTbl.idMap.getSlot ty
          let bdSl := st.proofTbl.idMap.getSlot bd
          if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then
            failExportReject
          else bindExprNodeSt st extId tagCode tySl bdSl

def processExportExprLetE (st : ExportLoadState) (extId : Nat) (ef : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !jObjKeysAllowedAndNodup ef #[kName, kType, kValue, kBody, kNondep] then failExportReject
  else
    let okNd : Bool := match jObjGet? ef kNondep with
      | none => true | some v => (jValToBool? v).isSome
    if !okNd then failExportReject
    else match jObjGetNat? ef kName with
    | none => failExportReject
    | some bnm =>
      match jObjGetNat? ef kType with
      | none => failExportReject
      | some ty =>
        match jObjGetNat? ef kValue with
        | none => failExportReject
        | some vl =>
          match jObjGetNat? ef kBody with
          | none => failExportReject
          | some bd =>
            let nmSl := st.names.idMap.getSlot bnm
            let tySl := st.proofTbl.idMap.getSlot ty
            let vlSl := st.proofTbl.idMap.getSlot vl
            let bdSl := st.proofTbl.idMap.getSlot bd
            if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || bdSl == notFound32 then
              failExportReject
            else bindExprLetSt st extId tySl vlSl bdSl

def processExportExprLitMData (st : ExportLoadState) (extId : Nat) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  match jObjGetStr? fs kStrVal with
  | some sb => bindExprStrSt st extId sb
  | none =>
    match jObjGetStr? fs kByteArrayVal with
    | some hb =>
      if !Nat.beq (hb.size % 2) 0 || !isValidHexByteStrLoop hb hb.size 0 then
        failExportReject
      else bindExprNodeSt st extId 11 0 0
    | none =>
      match jObjGetObj? fs kMData with
      | some mf =>
        match jObjGetNat? mf kExpr with
        | some sub =>
          let subSl := st.proofTbl.idMap.getSlot sub
          if subSl == notFound32 then failExportReject
          else bindExprNodeSt st extId 10 subSl 0
        | none => failExportReject
      | none => failExportReject

def processExportExprProjLit (st : ExportLoadState) (extId : Nat) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  match jObjGetObj? fs kProj with
  | some pf =>
    if !jObjKeysAllowedAndNodup pf #[kTypeName, kIdx, kStruct] then failExportReject
    else match jObjGetNat? pf kTypeName with
    | none => failExportReject
    | some tnm =>
      match jObjGetNat? pf kIdx with
      | none => failExportReject
      | some fIdx =>
        match jObjGetNat? pf kStruct with
        | none => failExportReject
        | some sub =>
          let tnmSl := st.names.idMap.getSlot tnm
          let subSl := st.proofTbl.idMap.getSlot sub
          if tnmSl == notFound32 || subSl == notFound32 || Nat.ble 4294967296 fIdx then failExportReject
          else bindExprProjSt st extId tnmSl (UInt32.ofNat fIdx) subSl
  | none =>
    match jObjGetStr? fs kNatVal with
    | some ns =>
      let (okN, v, pEnd) := parseJsonNat ns ns.size 0 38654705
      if !okN || !Nat.beq pEnd ns.size then failExportReject
      else bindExprNatSt st extId v
    | none => processExportExprLitMData st extId fs

def processExportExprObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !Nat.beq fs.size 2 then failExportReject
  else match jObjGetNat? fs kIe with
  | none => failExportReject
  | some extId =>
    if st.proofTbl.idMap.getSlot extId != notFound32 then failExportReject
    else match jObjGetNat? fs kBVar with
    | some bv =>
      if Nat.ble 4294967296 bv then failExportReject
      else bindExprNodeSt st extId 0 (UInt32.ofNat bv) 0
    | none =>
      match jObjGetNat? fs kSort with
      | some u =>
        let uSl := st.levels.idMap.getSlot u
        if uSl == notFound32 then failExportReject
        else bindExprNodeSt st extId 1 uSl 0
      | none =>
        match jObjGetObj? fs kConst with
        | some cf => processExportExprConst st extId cf
        | none =>
          match jObjGetObj? fs kApp with
          | some af =>
            if !jObjKeysAllowedAndNodup af #[kFn, kArg] then failExportReject
            else match jObjGetNat? af kFn with
            | none => failExportReject
            | some f =>
              match jObjGetNat? af kArg with
              | none => failExportReject
              | some a =>
                let fSl := st.proofTbl.idMap.getSlot f
                let aSl := st.proofTbl.idMap.getSlot a
                if fSl == notFound32 || aSl == notFound32 then failExportReject
                else bindExprNodeSt st extId 3 fSl aSl
          | none =>
            match jObjGetObj? fs kLam with
            | some lf => processExportExprBinder st extId 4 lf
            | none =>
              match jObjGetObj? fs kForallE with
              | some ff => processExportExprBinder st extId 5 ff
              | none =>
                match jObjGetObj? fs kLetE with
                | some ef => processExportExprLetE st extId ef
                | none => processExportExprProjLit st extId fs

/-! ## Inductive Block Validation & Verified `IxCK.Kernel.Checker.Native` Installation (Fix #2!) -/

def parseHintVal (jv : JVal) : Bool × ReducibilityHint × UInt32 × UInt32 :=
  match jValToStr? jv with
  | some bs =>
    if eqBytesKey bs kOpaque then (true, .opaque, hintOpaque, 0)
    else if eqBytesKey bs kAbbrev then (true, .abbrev, hintAbbrev, 0)
    else (false, .opaque, 0, 0)
  | none =>
    match jValToObj? jv with
    | some fs =>
      match jObjGetNat? fs kRegular with
      | some h => (Nat.blt h 0x100000000, .regular h, hintRegular, UInt32.ofNat h)
      | none => (false, .opaque, 0, 0)
    | none => (false, .opaque, 0, 0)

def parseQuotKind : Array UInt8 → Option QuotKind
  | bs =>
    if eqBytesKey bs kType then some .type
    else if eqBytesKey bs kCtor then some .ctor
    else if eqBytesKey bs kLift then some .lift
    else if eqBytesKey bs kInd then some .ind
    else none

/-- Syntactic Π-telescope length (matches Lean's `check_constructors` / `con-leche` `indPiTeleLen`). -/
def indPiTeleLen : Expr .anon → Nat
  | .forallE _ b _ => indPiTeleLen b + 1
  | _ => 0

/-- Build sequential `[0, 1, ..., n - 1]` `Array UInt32`. -/
def mkSeqU32Loop : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, i, acc => mkSeqU32Loop rem (i + 1) (acc.push (UInt32.ofNat i))

/-- Map constant level-parameter canonical name slots against the inductive block's base `ty0Lps`:
any parameter in `ty0Lps` gets its index `0 .. ty0Lps.size - 1`, and any extra parameter
(such as a large eliminator's elimination universe `u_1`) gets `ty0Lps.size + extraIdx`!
This guarantees `T.rec.{u_1, u, ...}` receives `elim :: lps` matching `BlockParts.blockShape?`! -/
def mapIndLvlParamNums (ty0Lps constLps : Array UInt32) : Array UInt32 :=
  let rec go : Nat → Nat → Nat → Array UInt32 → Array UInt32
    | 0, _, _, acc => acc
    | rem + 1, i, extra, acc =>
      if Nat.ble constLps.size i then acc
      else
        let nm := constLps.getD i 0
        let pos := findLvlParamIdxLoop ty0Lps nm ty0Lps.size 0
        if pos != notFound32 then go rem (i + 1) extra (acc.push pos)
        else go rem (i + 1) (extra + 1) (acc.push (UInt32.ofNat (ty0Lps.size + extra)))
  go constLps.size 0 0 (emptyU32 constLps.size)

structure ParsedIndType where
  nameSlot   : UInt32
  lps        : Array UInt32
  lpNums     : Array UInt32
  typeExpr   : Expr .anon
  numParams  : Nat
  numNested  : Nat
  allSlots   : Array UInt32
  ctorSlots  : Array UInt32
  hasFlags   : Bool
  fImpred    : Bool
  fIsK       : Bool
  fHasProj   : Bool
  fHasEta    : Bool
  fHasLarge  : Bool
  deriving Inhabited

structure ParsedIndCtor where
  nameSlot   : UInt32
  lps        : Array UInt32
  lpNums     : Array UInt32
  typeExpr   : Expr .anon
  numParams  : Nat
  numFields  : Nat
  cidxOpt    : Option Nat
  inductOpt  : Option UInt32
  deriving Inhabited

structure ParsedIndRec where
  nameSlot   : UInt32
  lps        : Array UInt32
  lpNums     : Array UInt32
  typeExpr   : Expr .anon
  numParams  : Nat
  numMotives : Nat
  numMinors  : Nat
  numIndices : Nat
  isK        : Bool
  rulesPin   : List (RecRule .anon)
  rulesChk   : List (RecRule .anon)
  deriving Inhabited

def checkTypeFlagsField (fs : Array (Array UInt8 × JVal)) :
    UInt32 × Bool × Bool × Bool × Bool × Bool × Bool :=
  let hasAny :=
    (jObjGet? fs kIsImpredicative).isSome || (jObjGet? fs kIsK).isSome ||
    (jObjGet? fs kHasProjections).isSome || (jObjGet? fs kHasEta).isSome ||
    (jObjGet? fs kHasLargeElim).isSome
  if !hasAny then (arenaAccept, false, false, false, false, false, false)
  else match jObjGetBool? fs kIsImpredicative with
  | none => (arenaReject, false, false, false, false, false, false)
  | some b0 => match jObjGetBool? fs kIsK with
    | none => (arenaReject, false, false, false, false, false, false)
    | some b1 => match jObjGetBool? fs kHasProjections with
      | none => (arenaReject, false, false, false, false, false, false)
      | some b2 => match jObjGetBool? fs kHasEta with
        | none => (arenaReject, false, false, false, false, false, false)
        | some b3 => match jObjGetBool? fs kHasLargeElim with
          | none => (arenaReject, false, false, false, false, false, false)
          | some b4 => (arenaAccept, true, b0, b1, b2, b3, b4)

def u32ArrEq (a b : Array UInt32) : Bool :=
  if !Nat.beq a.size b.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | r + 1, i =>
        if Nat.ble a.size i then true
        else if a.getD i 0 != b.getD i 0 then false
        else go r (i + 1)
    go a.size 0

def u32ArrTailEq (a b : Array UInt32) : Bool :=
  if !Nat.beq a.size (b.size + 1) then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | r + 1, i =>
        if Nat.ble b.size i then true
        else if a.getD (i + 1) 0 != b.getD i 0 then false
        else go r (i + 1)
    go b.size 0

def allowedKeysIndType (_ : Nat) : Array AsciiKey :=
  #[kName, kLevelParams, kType, kNumParams, kNumIndices,
    kAll, kCtors, kNumNested, kIsRec, kIsUnsafe, kIsReflexive,
    kIsImpredicative, kIsK, kHasProjections, kHasEta, kHasLargeElim]

def allowedKeysIndCtor (_ : Nat) : Array AsciiKey :=
  #[kName, kLevelParams, kType, kInduct, kCidx,
    kNumParams, kNumFields, kIsUnsafe]

def allowedKeysIndRec (_ : Nat) : Array AsciiKey :=
  #[kName, kLevelParams, kType, kAll, kNumParams,
    kNumIndices, kNumMotives, kNumMinors, kRules, kK, kIsUnsafe]

/-- Shared header extraction (`name`, `levelParams`, `type`) across all decl & inductive handlers. -/
def extractDeclHeader (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    Bool × UInt32 × UInt32 × Array UInt32 :=
  match jObjGetNat? fs kName with
  | none => (false, 0, 0, #[])
  | some nmExt =>
    match jObjGetArr? fs kLevelParams with
    | none => (false, 0, 0, #[])
    | some lpsArr =>
      match jObjGetNat? fs kType with
      | none => (false, 0, 0, #[])
      | some tyExt =>
        let nmSl := st.names.idMap.getSlot nmExt
        let tySl := st.proofTbl.idMap.getSlot tyExt
        let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
        if nmSl == notFound32 || tySl == notFound32 || !okL || !u32ArrNodupLoop lps lps.size 0 then
          (false, 0, 0, #[])
        else (true, nmSl, tySl, lps)

def parseIndTypesLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32) :
    Nat → Nat → Array ParsedIndType → UInt32 × Array ParsedIndType
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match jValToObj? (arr.getD i .jNull) with
      | none => (arenaReject, acc)
      | some fs =>
        if !jObjKeysAllowedAndNodup fs (allowedKeysIndType 0) then
          (arenaReject, acc)
        else
          let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
          if !okHdr then (arenaReject, acc)
          else match jObjGetNat? fs kNumParams with
          | none => (arenaReject, acc)
          | some nP => match jObjGetArr? fs kAll with
            | none => (arenaReject, acc)
            | some allArr => match jObjGetArr? fs kCtors with
              | none => (arenaReject, acc)
              | some ctorsArr => match jObjGetBool? fs kIsUnsafe with
                | none => (arenaReject, acc)
                | some isUns =>
                  let (okA, allS) := extractNameSlotArrLoop st.names allArr allArr.size 0 (emptyU32 allArr.size)
                  let (okC, ctS) := extractNameSlotArrLoop st.names ctorsArr ctorsArr.size 0 (emptyU32 ctorsArr.size)
                  let (stFl, hasFl, bIm, bK, bPr, bEt, bLg) := checkTypeFlagsField fs
                  let nNest := match jObjGetNat? fs kNumNested with | some nn => nn | none => 0
                  if !okA || !okC || stFl != arenaAccept then
                    (arenaReject, acc)
                  else if isUns then (arenaDecline, acc)
                  else
                    let baseLps := if Nat.beq i 0 then lps else ty0Lps
                    let lpNums := mapIndLvlParamNums baseLps lps
                    let (stE, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
                    if stE != arenaAccept then (stE, acc)
                    else
                      let recT : ParsedIndType := ⟨nmSl, lps, lpNums, tyE, nP, nNest, allS, ctS, hasFl, bIm, bK, bPr, bEt, bLg⟩
                      parseIndTypesLoop st arr baseLps rem (i + 1) (acc.push recT)

def parseIndCtorsLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32) :
    Nat → Nat → Array ParsedIndCtor → UInt32 × Array ParsedIndCtor
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match jValToObj? (arr.getD i .jNull) with
      | none => (arenaReject, acc)
      | some fs =>
        if !jObjKeysAllowedAndNodup fs (allowedKeysIndCtor 0) then
          (arenaReject, acc)
        else
          let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
          if !okHdr then (arenaReject, acc)
          else match jObjGetNat? fs kNumParams with
          | none => (arenaReject, acc)
          | some nP => match jObjGetNat? fs kNumFields with
            | none => (arenaReject, acc)
            | some nF => match jObjGetBool? fs kIsUnsafe with
              | none => (arenaReject, acc)
              | some isUns =>
                let cidxOpt := jObjGetNat? fs kCidx
                let (okInd, inductOpt) : Bool × Option UInt32 :=
                  match jObjGet? fs kInduct with
                  | none => (true, none)
                  | some v =>
                    match jValToNat? v with
                    | some inExt =>
                      let sl := st.names.idMap.getSlot inExt
                      if sl == notFound32 then (false, none) else (true, some sl)
                    | none => (false, none)
                if !okInd then (arenaReject, acc)
                else if isUns then (arenaDecline, acc)
                else
                  let lpNums := mapIndLvlParamNums ty0Lps lps
                  let (stE, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
                  if stE != arenaAccept then (stE, acc)
                  else
                    let recC : ParsedIndCtor := ⟨nmSl, lps, lpNums, tyE, nP, nF, cidxOpt, inductOpt⟩
                    parseIndCtorsLoop st arr ty0Lps rem (i + 1) (acc.push recC)

def parseIndRecRulesLoop (st : ExportLoadState) (rArr : Array JVal)
    (lps lpNums : Array UInt32) (isK : Bool) :
    Nat → Nat → List (RecRule .anon) → List (RecRule .anon) →
    UInt32 × List (RecRule .anon) × List (RecRule .anon)
  | 0, _, accPin, accChk => (arenaAccept, accPin.reverse, accChk.reverse)
  | rem + 1, i, accPin, accChk =>
    if Nat.ble rArr.size i then (arenaAccept, accPin.reverse, accChk.reverse)
    else match jValToObj? (rArr.getD i .jNull) with
      | none => (arenaReject, [], [])
      | some rfs =>
        if !jObjKeysAllowedAndNodup rfs #[kCtor, kNfields, kRhs] then (arenaReject, [], [])
        else match jObjGetNat? rfs kCtor with
        | none => (arenaReject, [], [])
        | some cExt => match jObjGetNat? rfs kNfields with
          | none => (arenaReject, [], [])
          | some nf => match jObjGetNat? rfs kRhs with
            | none => (arenaReject, [], [])
            | some rhsExt =>
              let cSl := st.names.idMap.getSlot cExt
              let rhsSl := st.proofTbl.idMap.getSlot rhsExt
              if cSl == notFound32 || rhsSl == notFound32 then (arenaReject, [], [])
              else
                let (stR, rhsE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask rhsSl.toNat
                if stR != arenaAccept then (stR, [], [])
                else
                  let ck := st.names.keyOfSlot cSl.toNat
                  let rlPin : RecRule .anon := ⟨ck, nf, 0, .inert, rhsE, false, false, false⟩
                  let rlChk : RecRule .anon := ⟨ck, nf, 0, .inert, rhsE, isK, false, false⟩
                  parseIndRecRulesLoop st rArr lps lpNums isK rem (i + 1) (rlPin :: accPin) (rlChk :: accChk)

def parseIndRecsLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32)
    (tyNames : Array UInt32) :
    Nat → Nat → Array ParsedIndRec → UInt32 × Array ParsedIndRec
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match jValToObj? (arr.getD i .jNull) with
      | none => (arenaReject, acc)
      | some fs =>
        if !jObjKeysAllowedAndNodup fs (allowedKeysIndRec 0) then
          (arenaReject, acc)
        else
          let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
          if !okHdr then (arenaReject, acc)
          else match jObjGetNat? fs kNumParams with
          | none => (arenaReject, acc)
          | some nP => match jObjGetNat? fs kNumMotives with
            | none => (arenaReject, acc)
            | some nMo => match jObjGetNat? fs kNumMinors with
              | none => (arenaReject, acc)
              | some nMi => match jObjGetNat? fs kNumIndices with
                | none => (arenaReject, acc)
                | some nIx => match jObjGetBool? fs kK with
                  | none => (arenaReject, acc)
                  | some isK => match jObjGetArr? fs kRules with
                    | none => (arenaReject, acc)
                    | some rulesArr => match jObjGetArr? fs kAll with
                      | none => (arenaReject, acc)
                      | some allArr => match jObjGetBool? fs kIsUnsafe with
                        | none => (arenaReject, acc)
                        | some isUns =>
                          let (okA, allS) := extractNameSlotArrLoop st.names allArr allArr.size 0 (emptyU32 allArr.size)
                          if !okA || !u32ArrEq allS tyNames then
                            (arenaReject, acc)
                          else if isUns then (arenaDecline, acc)
                          else
                            let lpNums := mapIndLvlParamNums ty0Lps lps
                            let (stE, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
                            if stE != arenaAccept then (stE, acc)
                            else
                              let (stRs, rlsPin, rlsChk) :=
                                parseIndRecRulesLoop st rulesArr lps lpNums isK rulesArr.size 0 [] []
                              if stRs != arenaAccept then (stRs, acc)
                              else
                                let recR : ParsedIndRec := ⟨nmSl, lps, lpNums, tyE, nP, nMo, nMi, nIx, isK, rlsPin, rlsChk⟩
                                parseIndRecsLoop st arr ty0Lps tyNames rem (i + 1) (acc.push recR)

def findCtorBySlotLoop (cts : Array ParsedIndCtor) (slot : UInt32) :
    Nat → Nat → Option ParsedIndCtor
  | 0, _ => none
  | rem + 1, i =>
    if Nat.ble cts.size i then none
    else
      let c := cts.getD i default
      if c.nameSlot == slot then some c
      else findCtorBySlotLoop cts slot rem (i + 1)

def checkShapelessFormersLoop (st : ExportLoadState) :
    List (ConstantInfo .anon) → CheckCache .anon → LiftCache .anon → UnliftCache .anon → UInt32
  | [], _, _, _ => arenaDecline
  | .indInfo cv _ :: rest, cache, lc, uc =>
    match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit cv cache lc uc with
    | .error _ => arenaReject
    | .ok ⟨_, _, c1, lc1, uc1⟩ => checkShapelessFormersLoop st rest c1 lc1 uc1
  | _ :: rest, cache, lc, uc => checkShapelessFormersLoop st rest cache lc uc

/-- Reorder stream recursors `rcs` into canonical motive class order `0, 1, ..., M - 1`
using `Ix.Kernel.classReadIdx` so mutual & nested blocks satisfy `checkBlockClassesFast`'s
`isRangeNatListFO 0 Ms.length rd.recCls` requirement regardless of NDJSON emission order! -/
def reorderIndRecsByClass (names : ExportNameTable) (trie : FinalTrie .anon)
    (memberNames : List (Key .anon)) (nPd : Nat) (rcs : Array ParsedIndRec) :
    Array ParsedIndRec :=
  if Nat.ble rcs.size 1 then rcs
  else
    let rec toShapes : Nat → Nat → List (RecShape .anon) → List (RecShape .anon)
      | 0, _, acc => acc.reverse
      | r + 1, i, acc =>
        if Nat.ble rcs.size i then acc.reverse
        else
          let rc := rcs.getD i default
          let cv : ConstantVal .anon :=
            ⟨names.keyOfSlot rc.nameSlot.toNat, u32ArrToNatListLoop rc.lpNums rc.lpNums.size 0 [], rc.typeExpr⟩
          let rP := rc.numParams + rc.numMotives + rc.numMinors
          let mI := rP + rc.numIndices
          toShapes r (i + 1) (⟨cv, rP, mI, 0, rc.rulesChk⟩ :: acc)
    let shapes := toShapes rcs.size 0 []
    match classReadIdx memberNames nPd trie shapes with
    | none => rcs
    | some rd =>
      let m := rcs.size
      if !Nat.beq rd.recCls.length m then rcs
      else
        let rec fillArr : Nat → List Nat → Array ParsedIndRec → Array UInt8 →
            Bool × Array ParsedIndRec
          | _, [], out, _ => (true, out)
          | i, cls :: rest, out, seen =>
            if !Nat.blt cls m || seen.getD cls 0 != (0 : UInt8) then (false, out)
            else fillArr (i + 1) rest (out.setIfInBounds cls (rcs.getD i default))
              (seen.setIfInBounds cls 1)
        let rec mkFillRec : Nat → Array ParsedIndRec → Array ParsedIndRec
          | 0, acc => acc
          | n + 1, acc => mkFillRec n (acc.push default)
        let (ok, ordered) :=
          fillArr 0 rd.recCls (mkFillRec m (Array.emptyWithCapacity m)) (mkFillU8 m 0)
        if ok then ordered else rcs

/-- Exact Lean / `con-leche` `targetRecPins` recursor name-set validation:
* Member recursors `0 .. k-1` MUST be named `T_0.rec, ..., T_{k-1}.rec`.
* Nested auxiliary recursors `k .. M-1` MUST form the exact set `{T_0.rec_1, ..., T_0.rec_{M-k}}`. -/
def checkRecNamesExact (names : ExportNameTable) (tys : Array ParsedIndType)
    (rcsOrd : Array ParsedIndRec) : Bool :=
  let k := tys.size
  let m := rcsOrd.size
  if Nat.blt m k then false
  else
    let rec chkOwn : Nat → Nat → Bool
      | 0, _ => true
      | r + 1, i =>
        if Nat.ble k i then true
        else if !names.isRecOfSlot (rcsOrd.getD i default).nameSlot (tys.getD i default).nameSlot then false
        else chkOwn r (i + 1)
    if !chkOwn k 0 then false
    else
      let nAux := m - k
      let t0Slot := (tys.getD 0 default).nameSlot
      let rec chkAuxSet : Nat → Nat → Bool
        | 0, _ => true
        | r + 1, j =>
          if Nat.ble nAux j then true
          else
            let rec findJ : Nat → Nat → Bool
              | 0, _ => false
              | r2 + 1, idx =>
                if Nat.ble nAux idx then false
                else if names.isAuxRecOfSlot (rcsOrd.getD (k + idx) default).nameSlot t0Slot (j + 1) then true
                else findJ r2 (idx + 1)
            if findJ nAux 0 then chkAuxSet r (j + 1) else false
      chkAuxSet nAux 0

def kindsHasRecCtor : List NestFieldKind → Bool
  | [] => false
  | fk :: rest =>
    match fk with
    | .ordinary => kindsHasRecCtor rest
    | .recursive _ => true
    | .reflexive _ => true
    | .inProgress => true
    | .nested _ => true

def kindsHasRecMember : List (List NestFieldKind) → Bool
  | [] => false
  | cs :: rest => kindsHasRecCtor cs || kindsHasRecMember rest

def kindsHasRec : List (List (List NestFieldKind)) → Bool
  | [] => false
  | ms :: rest => kindsHasRecMember ms || kindsHasRec rest

def memberFlagsCheckExport (p : BlockShape .anon) (isRec : Bool) (i : Nat)
    (ms : MemberShape .anon) (t : ParsedIndType) : Bool :=
  let singleZeroCtor := match ms.ctors with | [c] => Nat.beq c.2 0 | _ => false
  let okK := !t.fIsK || (Nat.beq i 0 && Nat.beq p.members.length 1 && p.isProp && singleZeroCtor)
  let okP := !t.fHasProj || (Nat.beq ms.ctors.length 1 && Nat.beq ms.nIdx 0 && !t.fImpred)
  let okE := !t.fHasEta || (t.fHasProj && !isRec)
  okK && okP && okE

def blockFlagsCheckExport (tys : Array ParsedIndType) (p : BlockShape .anon) (isRec : Bool)
    (Ms : List (TargetMajor .anon)) (trie : FinalTrie .anon) : Bool :=
  let k := tys.size
  let t0 := tys.getD 0 default
  if !t0.hasFlags then true
  else if !Nat.beq k p.members.length then false
  else
    let rec agreeAll : Nat → Nat → Bool
      | 0, _ => true
      | r + 1, i =>
        if Nat.ble k i then true
        else
          let ti := tys.getD i default
          if ti.fImpred != t0.fImpred || ti.fHasLarge != t0.fHasLarge then false
          else agreeAll r (i + 1)
    if !agreeAll k 0 then false
    else if t0.fImpred && !p.isProp then false
    else if t0.fHasLarge != p.large then false
    else
      let nCtors := (blockAllCtorsFO p.members).length
      let largeAllowed :=
        !t0.fImpred &&
        (p.resSort.isNeverZero ||
         (Nat.beq k 1 &&
          (Nat.beq nCtors 0 || (Nat.beq nCtors 1 && (t0.fHasEta || t0.fIsK)))))
      if t0.fHasLarge && !largeAllowed then false
      else
        let rec chkMembers : Nat → List (MemberShape .anon) → Bool
          | _, [] => true
          | i, ms :: rest =>
            if memberFlagsCheckExport p isRec i ms (tys.getD i default) then
              chkMembers (i + 1) rest
            else false
        if !chkMembers 0 p.members then false
        else
          let rec chkNestMs : List (TargetMajor .anon) → Bool
            | [] => true
            | M :: rest =>
              if M.member.isNone then
                let mZero := match M.ctors with | [c] => Nat.beq c.2 0 | _ => false
                let hasProj := (indexedFind? trie 0 (projTableName M.ind)).isSome
                if (p.isProp && mZero) || (t0.fImpred && hasProj) then false
                else chkNestMs rest
              else chkNestMs rest
          chkNestMs Ms

def consBlockRecsNoRules (p : BlockShape .anon) :
    Nat → List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) → Env .anon → Env .anon
  | _, [], env => env
  | m, (cv, _, _) :: rest, env =>
    consBlockRecsNoRules p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) [] :: env.consts⟩

def findMemberFlagsByKey (names : ExportNameTable) (tys : Array ParsedIndType) (k : Key .anon) :
    Option ParsedIndType :=
  let rec go : Nat → Nat → Option ParsedIndType
    | 0, _ => none
    | r + 1, i =>
      if Nat.ble tys.size i then none
      else
        let ti := tys.getD i default
        if keyEqArr (names.keyOfSlot ti.nameSlot.toNat) k then some ti
        else go r (i + 1)
  go tys.size 0

def patchRecRulesByFlags (fIsK fHasEta : Bool) : List (RecRule .anon) → List (RecRule .anon)
  | [] => []
  | rl :: rest =>
    { rl with k := rl.k && fIsK, eta := rl.eta && fHasEta } :: patchRecRulesByFlags fIsK fHasEta rest

def patchAddedByFlags (names : ExportNameTable) (tys : Array ParsedIndType)
    (cis : List (ConstantInfo .anon)) : List (ConstantInfo .anon) :=
  let t0 := tys.getD 0 default
  if !t0.hasFlags then cis
  else
    let rec go : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon)
      | [], acc => acc.reverse
      | ci :: rest, acc =>
        match ci with
        | .projInfo tbl =>
          match findMemberFlagsByKey names tys tbl.structName with
          | some ti => if ti.fHasProj then go rest (ci :: acc) else go rest acc
          | none => go rest (ci :: acc)
        | .indInfo cv caps =>
          match findMemberFlagsByKey names tys cv.name with
          | some ti =>
            let caps' : IndCaps .anon :=
              { caps with
                eta      := caps.eta && ti.fHasEta
                unitlike := caps.unitlike && ti.fHasEta
                ruleK    := caps.ruleK && ti.fIsK }
            go rest (.indInfo cv caps' :: acc)
          | none => go rest (ci :: acc)
        | .recInfo cv mI rP rules =>
          let rules' := patchRecRulesByFlags t0.fIsK t0.fHasEta rules
          go rest (.recInfo cv mI rP rules' :: acc)
        | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .ctorInfo _ _ _ => go rest (ci :: acc)
    go cis []

/-- Verified `IxCK.Kernel.Checker.UniformFast` inductive block checker with full Lean 4.37
(`3.2.0`) `IndFlags` validation and small-eliminator `hasLargeElim = false` (`rules = []`) support! -/
def checkExportIndBlock (names : ExportNameTable) (tys : Array ParsedIndType)
    (rcsOrd : Array ParsedIndRec) (trie₀ : FinalTrie .anon)
    (block : List (ConstantInfo .anon)) (p₀ : BlockParts .anon) (natOps : Bool) :
    Option (List (ConstantInfo .anon)) :=
  let t0 := tys.getD 0 default
  if !t0.hasFlags then
    match checkBlockWithTrie trie₀ block p₀ natOps with
    | .error _ => none
    | .ok added => some added
  else
    let allEmptyRules :=
      let rec chkE : Nat → Nat → Bool
        | 0, _ => true
        | r + 1, i =>
          if Nat.ble rcsOrd.size i then true
          else if !(rcsOrd.getD i default).rulesChk.isEmpty then false
          else chkE r (i + 1)
      chkE rcsOrd.size 0
    if !t0.fHasLarge && !allEmptyRules then none
    else
      let memberNames := blockMemberNamesFO p₀.members
      let allCtorNames := mapCtorNames (blockAllCtorsFO p₀.members)
      if !(keysNodupFO allCtorNames && keysNodupFO memberNames) then none
      else if keyListContainsFO memberNames boolTrueName ||
              keyListContainsFO memberNames boolFalseName then none
      else
        let isRecRaw := blockRawRecFO p₀
        match checkBlockIndsFast Env.empty trie₀ p₀ isRecRaw natOps with
        | .error _ => none
        | .ok (added₁, cvTas, p₁) =>
          let pC := p₀.complete p₁
          let trie₁ := overlayListChrono trie₀ added₁.consts.reverse
          match checkBlockCtorsFast trie₀ trie₁ pC.toBlockShape natOps pC.members cvTas with
          | .error _ => none
          | .ok (ctorsAs, sortsss, singleCtorSub) =>
            match blockNestCtxFO pC.toBlockShape cvTas trie₁ with
            | .error _ => none
            | .ok (ctx, holes) =>
              match checkBlockClassesFast trie₁ pC.toBlockShape ctx.params ctorsAs natOps with
              | .error _ => none
              | .ok (rd, Ms, auxList) =>
                match checkBlockPositivityFast trie₁ pC cvTas ctorsAs natOps with
                | .error _ => none
                | .ok (kinds, _, pos) =>
                  let isRecReal := kindsHasRec kinds
                  if !blockFlagsCheckExport tys pC.toBlockShape isRecReal Ms trie₀ then none
                  else
                    match nestSeedsFO ctx natOps (classSeedsFO ctx holes Ms) pos with
                    | .error _ => none
                    | .ok stN =>
                      match checkBlockIdxSortsFast trie₁ pC.toBlockShape natOps pC.members cvTas with
                      | .error _ => none
                      | .ok _ =>
                        let added₂ := consBlockCtors pC.nP ctorsAs added₁
                        let trie₂ := overlayListChrono trie₀ added₂.consts.reverse
                        let subForGen := if !t0.fHasLarge then false else singleCtorSub
                        match genRecCheckFast trie₂ pC.toBlockShape
                            (blockNestedBitFO pC.toBlockShape kinds)
                            subForGen ctx.params stN.ctorNfsRev.reverse rd Ms auxList cvTas
                            block natOps with
                        | .error _ => none
                        | .ok (out, trieR, _) =>
                          let okRules : Bool :=
                            if !t0.fHasLarge then
                              -- Small eliminator into `Prop` (`rules = []` verified above; check `!rc.isK`)
                              let rec chkNoK : Nat → Nat → Bool
                                | 0, _ => true
                                | r + 1, i =>
                                  if Nat.ble rcsOrd.size i then true
                                  else if (rcsOrd.getD i default).isK then false
                                  else chkNoK r (i + 1)
                              chkNoK rcsOrd.size 0
                            else
                              match streamRecsCheckFast trieR pC.toBlockShape auxList.length natOps
                                  pC.recs out with
                              | .error _ => false
                              | .ok _ => true
                          if !okRules then none
                          else
                            let added₃ :=
                              if !t0.fHasLarge then
                                consBlockRecsNoRules pC.toBlockShape 0 out added₂
                              else
                                consBlockRecsTIdx trie₂ pC.toBlockShape 0 out added₂
                            let trie₃ := overlayListChrono trie₀ added₃.consts.reverse
                            match checkBlockTablesTrie pC.toBlockShape (blockLpsFO pC.toBlockShape)
                                pC.members ctorsAs sortsss trie₃ added₃.consts with
                            | .error _ => none
                            | .ok addedRaw => some (patchAddedByFlags names tys addedRaw)

def isReservedNonDefKey (k : Key .anon) : Bool :=
  keyListContainsFO natOpNames k ||
  keyListContainsFO natDivModNames k ||
  keyIsCompilerTrustFO k ||
  keyEqArr k sorryAxName

def markPhaseADeclined (st : ExportLoadState) : ExportLoadState :=
  let ⟨s, hm, aa, _, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  ⟨s, hm, aa, true, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
   tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩

/-- Shared verified `IxCK.Kernel.Checker.Native` inductive-block certification & installation
over parsed `(tys, ctsOrd, rcsRaw)` (reused verbatim by BOTH `Export.lean` AND `Olean.lean`
so Pass-4 `P0-1` inductive validation is 100% identical across formats!). -/
def indCheckRecIdxLoop (names : ExportNameTable) (tys : Array ParsedIndType)
    (nPd : Nat) (rc : ParsedIndRec) : Nat → Nat → Bool
  | 0, _ => true
  | r2 + 1, ti =>
    if Nat.ble tys.size ti then true
    else
      let t := tys.getD ti default
      if names.isRecOfSlot rc.nameSlot t.nameSlot then
        match t.typeExpr.piSortTeleLen? with
        | some n => Nat.beq (nPd + rc.numIndices) n
        | none => true
      else indCheckRecIdxLoop names tys nPd rc r2 (ti + 1)

def indCheckRecCountsLoop (names : ExportNameTable) (tys : Array ParsedIndType)
    (ctsOrd : Array ParsedIndCtor) (rcsRaw : Array ParsedIndRec) (nPd : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i =>
    if Nat.ble rcsRaw.size i then true
    else
      let rc := rcsRaw.getD i default
      if !Nat.beq rc.numParams nPd ||
         !Nat.beq rc.numMotives tys.size ||
         !Nat.beq rc.numMinors ctsOrd.size then false
      else if !indCheckRecIdxLoop names tys nPd rc tys.size 0 then false
      else indCheckRecCountsLoop names tys ctsOrd rcsRaw nPd r (i + 1)

def indCheckBlockLps (tys : Array ParsedIndType) (ctsOrd : Array ParsedIndCtor)
    (rcsRaw : Array ParsedIndRec) (t0 : ParsedIndType) : Bool :=
  let rec goTL : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble tys.size i then true
      else if !u32ArrEq (tys.getD i default).lps t0.lps then false
      else goTL r (i + 1)
  let rec goCL : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble ctsOrd.size i then true
      else if !u32ArrEq (ctsOrd.getD i default).lps t0.lps then false
      else goCL r (i + 1)
  let r0 := rcsRaw.getD 0 default
  let r0IsLarge := u32ArrTailEq r0.lps t0.lps &&
    findLvlParamIdxLoop t0.lps (r0.lps.getD 0 notFound32) t0.lps.size 0 == notFound32
  let r0IsSmall := u32ArrEq r0.lps t0.lps
  let rec goRL : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble rcsRaw.size i then true
      else if !u32ArrEq (rcsRaw.getD i default).lps r0.lps then false
      else goRL r (i + 1)
  goTL tys.size 0 && goCL ctsOrd.size 0 && (r0IsLarge || r0IsSmall) && goRL rcsRaw.size 0

def indCheckNoReserved (names : ExportNameTable) (tys : Array ParsedIndType)
    (ctsOrd : Array ParsedIndCtor) (rcsRaw : Array ParsedIndRec) : Bool :=
  let rec chkT : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble tys.size i then true
      else if isReservedNonDefKey (names.keyOfSlot (tys.getD i default).nameSlot.toNat) then false
      else chkT r (i + 1)
  let rec chkC : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble ctsOrd.size i then true
      else if isReservedNonDefKey (names.keyOfSlot (ctsOrd.getD i default).nameSlot.toNat) then false
      else chkC r (i + 1)
  let rec chkR : Nat → Nat → Bool
    | 0, _ => true
    | r + 1, i =>
      if Nat.ble rcsRaw.size i then true
      else if isReservedNonDefKey (names.keyOfSlot (rcsRaw.getD i default).nameSlot.toNat) then false
      else chkR r (i + 1)
  chkT tys.size 0 && chkC ctsOrd.size 0 && chkR rcsRaw.size 0

def indBuildIndCisLoop (names : ExportNameTable) (tys : Array ParsedIndType) :
    Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | 0, _, acc => acc.reverse
  | r + 1, i, acc =>
    if Nat.ble tys.size i then acc.reverse
    else
      let t := tys.getD i default
      let cv : ConstantVal .anon :=
        ⟨names.keyOfSlot t.nameSlot.toNat, u32ArrToNatListLoop t.lpNums t.lpNums.size 0 [], t.typeExpr⟩
      indBuildIndCisLoop names tys r (i + 1) (.indInfo cv default :: acc)

def indBuildCtorCisLoop (names : ExportNameTable) (ctsOrd : Array ParsedIndCtor) :
    Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | 0, _, acc => acc.reverse
  | r + 1, i, acc =>
    if Nat.ble ctsOrd.size i then acc.reverse
    else
      let c := ctsOrd.getD i default
      let cv : ConstantVal .anon :=
        ⟨names.keyOfSlot c.nameSlot.toNat, u32ArrToNatListLoop c.lpNums c.lpNums.size 0 [], c.typeExpr⟩
      indBuildCtorCisLoop names ctsOrd r (i + 1) (.ctorInfo cv c.numParams c.numFields :: acc)

def indBuildRecCisLoop (names : ExportNameTable) (rcs : Array ParsedIndRec) (useChk : Bool) :
    Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
  | 0, _, acc => acc.reverse
  | r + 1, i, acc =>
    if Nat.ble rcs.size i then acc.reverse
    else
      let rc := rcs.getD i default
      let cv : ConstantVal .anon :=
        ⟨names.keyOfSlot rc.nameSlot.toNat, u32ArrToNatListLoop rc.lpNums rc.lpNums.size 0 [], rc.typeExpr⟩
      let rP := rc.numParams + rc.numMotives + rc.numMinors
      let mI := rP + rc.numIndices
      let rls := if useChk then rc.rulesChk else rc.rulesPin
      indBuildRecCisLoop names rcs useChk r (i + 1) (.recInfo cv mI rP rls :: acc)

def indMemberNamesLoop (names : ExportNameTable) (tys : Array ParsedIndType) :
    Nat → Nat → List (Key .anon) → List (Key .anon)
  | 0, _, acc => acc.reverse
  | r + 1, i, acc =>
    if Nat.ble tys.size i then acc.reverse
    else indMemberNamesLoop names tys r (i + 1) (names.keyOfSlot (tys.getD i default).nameSlot.toNat :: acc)

def indCheckRecKLoop (names : ExportNameTable) (t0 : ParsedIndType) (rcs : Array ParsedIndRec)
    (ctx' : FinalHEnv .anon) (limit' : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i =>
    if Nat.ble rcs.size i then true
    else
      let rc := rcs.getD i default
      let rk := names.keyOfSlot rc.nameSlot.toNat
      let expK : Bool :=
        if t0.hasFlags then
          if Nat.beq i 0 then t0.fIsK else false
        else
          match ctx'.indexedFind? limit' rk with
          | some (.recInfo _ _ _ _ isKGen) => isKGen
          | _ => false
      if rc.isK == expK then indCheckRecKLoop names t0 rcs ctx' limit' r (i + 1) else false

def installBasisAndMirrorBody (st : ExportLoadState) (kind : BasisKind)
    (cache0 : CheckCache .anon) (lc0 : LiftCache .anon) (startLim ng : UInt32) : ExportLoadState :=
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, _, _, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  let st0N : CachedCheckState .anon :=
    ⟨nc, nl, Env.empty, nt, cache0, lc0, nucC, DualArena.ofEmpty 32⟩
  match seqInstallBasis st0N kind with
  | .error _ => failExportReject
  | .ok st1N =>
    let st' : ExportLoadState :=
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev,
       st1N.ctx, st1N.limit, st1N.indTrie, st1N.cache, st1N.lc, st1N.uc, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
    mirrorNativeConstList st' kind.declsA startLim ng

def installBasisAndMirrorGo (st : ExportLoadState) (kind : BasisKind)
    (cache0 : CheckCache .anon) (lc0 : LiftCache .anon) (startLim ng : UInt32) : Nat → ExportLoadState
  | 0 => installBasisAndMirrorBody st kind cache0 lc0 startLim ng
  | r + 1 => installBasisAndMirrorGo st kind cache0 lc0 startLim ng r

@[inline] def installBasisAndMirror (st : ExportLoadState) (kind : BasisKind)
    (cache0 : CheckCache .anon) (lc0 : LiftCache .anon) (startLim ng : UInt32) : ExportLoadState :=
  installBasisAndMirrorGo st kind cache0 lc0 startLim ng 0

def certifyIndBlockBasis (st : ExportLoadState) (t0 : ParsedIndType) (rcs : Array ParsedIndRec)
    (kind : BasisKind) (cache0 : CheckCache .anon) (lc0 : LiftCache .anon)
    (startLim ng : UInt32) : ExportLoadState :=
  let expectedK := match kind with | .eqK => true | _ => false
  let rc0 := rcs.getD 0 default
  let basisFlagsOk : Bool :=
    if !t0.hasFlags then true
    else
      let okLg := t0.fHasLarge == true
      let okIm := !t0.fImpred
      let okKFl := match kind with
        | .eqK => t0.fIsK && !t0.fHasProj && !t0.fHasEta
        | .punitK => !t0.fIsK
        | .natK | .emptyK | .falseK => !t0.fIsK && !t0.fHasProj && !t0.fHasEta
        | .quotK => false
      okLg && okIm && okKFl && (rc0.isK == t0.fIsK)
  if rc0.isK != expectedK || !basisFlagsOk then failExportReject
  else installBasisAndMirror st kind cache0 lc0 startLim ng

def certifyIndBlockGeneral (st : ExportLoadState) (t0 : ParsedIndType) (tys : Array ParsedIndType)
    (rcs : Array ParsedIndRec) (blockForChk : List (ConstantInfo .anon))
    (nPd : Nat) (cache0 : CheckCache .anon) (lc0 : LiftCache .anon)
    (startLim ng : UInt32) : ExportLoadState :=
  if !checkRecNamesExact st.names tys rcs then failExportReject
  else if !declAnchorOkFO (.indDecl blockForChk nPd) then
    let status := checkShapelessFormersLoop st blockForChk cache0 lc0 st.nativeUC
    if status == arenaDecline then markPhaseADeclined st else failExportReject
  else if !indParamsOkFO nPd blockForChk then failExportReject
  else match blockParts?FO nPd blockForChk with
    | none =>
      let status := checkShapelessFormersLoop st blockForChk cache0 lc0 st.nativeUC
      if status == arenaDecline then markPhaseADeclined st else failExportReject
    | some p =>
      match checkExportIndBlock st.names tys rcs st.nativeTrie blockForChk p st.nativeCtx.natOps with
      | none => failExportReject
      | some added =>
        if !hAddedNoBackAux st.nativeCtx st.nativeLimit added then failExportReject
        else
          let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, _, _, nucC, ktc,
               tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
          match seqInstallList nc nl Env.empty nt lc0 added.reverse with
          | .error _ => failExportReject
          | .ok (ctx', limit', _, indTrie', lc') =>
            if !hAddedRecCtorsOk ctx' limit' added then failExportReject
            else if !indCheckRecKLoop nms t0 rcs ctx' limit' rcs.size 0 then
              failExportReject
            else
              let st' : ExportLoadState :=
                ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev,
                 ctx', limit', indTrie', cache0, lc', nucC, ktc,
                 tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
              mirrorNativeConstList st' added.reverse startLim ng

def certifyParsedIndBlock (st : ExportLoadState) (tys : Array ParsedIndType)
    (ctsOrd : Array ParsedIndCtor) (rcsRaw : Array ParsedIndRec)
    (isNested : Bool) (syntaxOnly : Bool := false) : ExportLoadState :=
  if Nat.beq tys.size 0 then failExportReject
  else
    let t0 := tys.getD 0 default
    let nPd := t0.numParams
    if !isNested && !indCheckRecCountsLoop st.names tys ctsOrd rcsRaw nPd rcsRaw.size 0 then
      failExportReject
    else if syntaxOnly then st
    else if Nat.beq rcsRaw.size 0 then failExportReject
    else if !indCheckBlockLps tys ctsOrd rcsRaw t0 then failExportReject
    else if !indCheckNoReserved st.names tys ctsOrd rcsRaw then failExportReject
    else
      let memberNames := indMemberNamesLoop st.names tys tys.size 0 []
      let rcs := reorderIndRecsByClass st.names st.nativeTrie memberNames nPd rcsRaw
      let indCis := indBuildIndCisLoop st.names tys tys.size 0 []
      let ctorCis := indBuildCtorCisLoop st.names ctsOrd ctsOrd.size 0 []
      let blockForPin := indCis ++ ctorCis ++ indBuildRecCisLoop st.names rcs false rcs.size 0 []
      let blockForChk := indCis ++ ctorCis ++ indBuildRecCisLoop st.names rcs true rcs.size 0 []
      let ng := st.names.nsGroup.getD t0.nameSlot.toNat 1
      let startLim := st.declSeq
      let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
      let (shapeOk, cache0, lc0) :=
        hIndShapeOkC nc nl blockForChk nca nlc
      if !shapeOk then failExportReject
      else
        let stClean : ExportLoadState :=
          ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt,
           CheckCache.empty 8 8 8 8, LiftCache.empty 16, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
        match basisPinHitFO blockForPin with
        | some kind => certifyIndBlockBasis stClean t0 rcs kind cache0 lc0 startLim ng
        | none => certifyIndBlockGeneral stClean t0 tys rcs blockForChk nPd cache0 lc0 startLim ng

/-- Full verified Phase-A validation & installation of an `{"inductive": ...}` block through
`validateInd` + exact block level-params + recursor reordering + `targetRecPins` name-set check
+ `IndFlags` validation + `IxCK.Kernel.Checker.Native`! -/
def processExportInductive (st : ExportLoadState) (tysArr ctorsArr recsArr : Array JVal)
    (syntaxOnly : Bool := false) : ExportLoadState :=
  if Nat.beq tysArr.size 0 then failExportReject
  else
    let (stT, tys) := parseIndTypesLoop st tysArr (emptyU32 0) tysArr.size 0 #[]
    if stT == arenaReject then failExportReject
    else if stT == arenaDecline then markPhaseADeclined st
    else
      let t0 := tys.getD 0 default
      let nPd := t0.numParams
      let f0 := t0.hasFlags
      let rec collectTyNames : Nat → Nat → Array UInt32 → Bool × Bool × Bool × Array UInt32
        | 0, _, acc => (true, true, false, acc)
        | r + 1, i, acc =>
          if Nat.ble tys.size i then (true, true, false, acc)
          else
            let t := tys.getD i default
            let (okFl, okNP, anyN, acc') := collectTyNames r (i + 1) (acc.push t.nameSlot)
            (okFl && (t.hasFlags == f0), okNP && Nat.beq t.numParams nPd,
             anyN || !Nat.beq t.numNested 0, acc')
      let (flagsAgree, npsAgree, isNested, tyNames) := collectTyNames tys.size 0 (emptyU32 tys.size)
      if !flagsAgree then failExportReject
      else if !npsAgree then markPhaseADeclined st
      else
        let rec chkAlls : Nat → Nat → Bool
          | 0, _ => true
          | r + 1, i =>
            if Nat.ble tys.size i then true
            else if !u32ArrEq (tys.getD i default).allSlots tyNames then false
            else chkAlls r (i + 1)
        if !chkAlls tys.size 0 then failExportReject
        else
          let (stC, ctsRaw) := parseIndCtorsLoop st ctorsArr t0.lps ctorsArr.size 0 #[]
          if stC == arenaReject then failExportReject
          else if stC == arenaDecline then markPhaseADeclined st
          else
            let rec gatherCtorNames : Nat → Nat → Array UInt32 → Array UInt32
              | 0, _, acc => acc
              | r + 1, i, acc =>
                if Nat.ble tys.size i then acc
                else
                  let cs := (tys.getD i default).ctorSlots
                  gatherCtorNames r (i + 1) (appendU32SliceLoop cs cs.size 0 acc)
            let flatCtorSlots := gatherCtorNames tys.size 0 (emptyU32 ctorsArr.size)
            if !u32ArrNodupLoop flatCtorSlots flatCtorSlots.size 0 ||
               !Nat.beq flatCtorSlots.size ctsRaw.size then
              failExportReject
            else
              let rec orderCtors : Nat → Nat → Array ParsedIndCtor → Bool × Array ParsedIndCtor
                | 0, _, acc => (true, acc)
                | r + 1, i, acc =>
                  if Nat.ble tys.size i then (true, acc)
                  else
                    let t := tys.getD i default
                    let rec inner : Nat → Nat → Array ParsedIndCtor → Bool × Array ParsedIndCtor
                      | 0, _, a => (true, a)
                      | r2 + 1, j, a =>
                        if Nat.ble t.ctorSlots.size j then (true, a)
                        else
                          let cn := t.ctorSlots.getD j 0
                          match findCtorBySlotLoop ctsRaw cn ctsRaw.size 0 with
                          | none => (false, a)
                          | some c =>
                            let okCidx := match c.cidxOpt with | none => true | some ci => Nat.beq ci j
                            let okInd := match c.inductOpt with | none => true | some iw => iw == t.nameSlot
                            let okFields := Nat.beq (nPd + c.numFields) (indPiTeleLen c.typeExpr)
                            if !okCidx || !okInd || !okFields then (false, a)
                            else inner r2 (j + 1) (a.push c)
                    let (okIn, acc1) := inner t.ctorSlots.size 0 acc
                    if !okIn then (false, acc1)
                    else orderCtors r (i + 1) acc1
              let (okOrd, ctsOrd) := orderCtors tys.size 0 #[]
              if !okOrd then failExportReject
              else
                let (stR, rcsRaw) := parseIndRecsLoop st recsArr t0.lps tyNames recsArr.size 0 #[]
                if stR == arenaReject then failExportReject
                else if stR == arenaDecline then markPhaseADeclined st
                else
                  certifyParsedIndBlock st tys ctsOrd rcsRaw isNested syntaxOnly

/-! ## Declaration Dispatch (`def`, `thm`, `opaque`, `axiom`, `quot`, `inductive`) -/

def processExportDefNatOp (st : ExportLoadState) (key : Key .anon) (cvRaw : ConstantVal .anon)
    (valE : Expr .anon) (valH : HExpr .anon) (hintK : ReducibilityHint) (ng : UInt32) :
    ExportLoadState :=
  match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
      cvRaw st.nativeCache st.nativeLC st.nativeUC with
  | .error _ => failExportReject
  | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
    if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH then
      failExportReject
    else
      let ⟨resOk, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
      if !resOk then failExportReject
      else match annotateCached exportPhaseAFuel st.nativeCtx false 0 valH c1a with
        | .err => failExportReject
        | .ok jvH c2 =>
          if !hAllLevelParamsDefined cv'.levelParams jvH then
            failExportReject
          else match inferCached exportPhaseAFuel st.nativeCtx 0 jvH c2 with
            | .err => failExportReject
            | .ok vtype c3 =>
              match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vtype tyH' c3 with
              | .err => failExportReject
              | .ok eqOk c4 =>
                if !eqOk then failExportReject
                else
                  let (jv, uc2) := hUnliftIfChanged valE valH jvH uc1
                  let ci : ConstantInfo .anon := .defnInfo cv' jv hintK
                  let hci : HConstInfo .anon := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hintK
                  let limit2 := st.nativeLimit + 1
                  let ctx2 := (st.nativeCtx.insertSlot (UInt32.ofNat limit2) hci).refreshCaps limit2
                  if !(hNatOpGuard ctx2 limit2 cv'.name &&
                       hAllNatOpStoredOk ctx2 limit2 (natOpDepsFO cv'.name)) then
                    markPhaseADeclined st
                  else
                    let rec liftEqs : List (Expr .anon × Expr .anon) → List (HExpr .anon × HExpr .anon)
                      | [] => []
                      | p :: ps => (HExpr.ofExpr p.1, HExpr.ofExpr p.2) :: liftEqs ps
                    let eqs := liftEqs (substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name))
                    if !hAllNatOpEqsResolveAt st.nativeCtx st.nativeLimit eqs then
                      markPhaseADeclined st
                    else match certifyNatEqsCached exportPhaseAFuel st.nativeCtx eqs c4 with
                      | .err => markPhaseADeclined st
                      | .ok certOk c5 =>
                        if !certOk then markPhaseADeclined st
                        else
                          let opBit := match key with
                            | .role r =>
                              match roleToCid? r with
                              | some c => capBitNatOp (natOpIdxOfCid c)
                              | none => (0 : UInt32)
                            | .id _ | .aux _ _ => (0 : UInt32)
                          let startLim := st.declSeq
                          let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, _, _, nt, _, _, _, ktc,
                               tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
                          let st1 : ExportLoadState :=
                            ⟨s, hm, aa, pd, im, nuc, ds, cc, noc + (1 : UInt32), nob ||| opBit,
                             nms, lv, pt, ev, ctx2, limit2, nt.overlay ci, c5, lc1, uc2, ktc,
                             tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
                          mirrorNativeConstList st1 [ci] startLim ng

def processExportDefOrdinary (st : ExportLoadState) (key : Key .anon) (lps : Array UInt32)
    (lpList : List Nat) (tyE valE : Expr .anon) (tyH valH : HExpr .anon)
    (hintK : ReducibilityHint) (hKind hHeight ng pOff pLen : UInt32)
    (srcFlag : UInt32 := taskFlagSrcExport) : ExportLoadState :=
  if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
     !hAllLevelParamsDefined lpList tyH ||
     !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
     !hAllLevelParamsDefined lpList valH then
    failExportReject
  else
    let (st1, cid) := ensureCidForKey st key
    let ⟨s, hm, aa, pd, im, nuc, lim, capsBefore, noc, nob, nms, lv, pt, ev0, nc0, nl0, nt0, nca0, nlc0, nucC0, ktc0,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st1
    let c0 := nca0.bumpIntern
    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC nc0 nl0 tyH c0
    if !tyResOk then failExportReject
    else
      let tyAnnRes : Ix.Kernel.CacheRes .anon :=
        if !HExpr.hasBLP tyH then .ok tyH c0a
        else annotateCached exportPhaseAFuel nc0 false 0 tyH c0a
      match tyAnnRes with
      | .err => failExportReject
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lpList tyA then failExportReject
        else
          let ⟨valResOk, c1a⟩ := hConstsResolveAtC nc0 nl0 valH c1
          if !valResOk then failExportReject
          else
            let valAnnRes : Ix.Kernel.CacheRes .anon :=
              if !HExpr.hasBLP valH then .ok valH c1a
              else annotateCached exportPhaseAFuel nc0 false 0 valH c1a
            match valAnnRes with
            | .err => failExportReject
            | .ok valA c2 =>
              if !hAllLevelParamsDefined lpList valA then failExportReject
              else
                let (tyRawA, uc1) := hUnliftIfChanged tyE tyH tyA nucC0
                let (valRawA, uc2) := hUnliftIfChanged valE valH valA uc1
                let limit' := nl0 + 1
                let hci : HConstInfo .anon := .defnInfo ⟨key, lpList, tyA⟩ valA hintK
                let ci : ConstantInfo .anon := .defnInfo ⟨key, lpList, tyRawA⟩ valRawA hintK
                let ctx' := (nc0.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                let trie' := nt0.overlay ci
                let (okTe, env1, tyId, dm1) := internKernelHExprToEnv ktc0 lpList 16384 tyA ev0 0
                let (okVe, env2, valId, dm2) :=
                  if okTe then internKernelHExprToEnv ktc0 lpList 16384 valA env1 dm1
                  else (false, env1, nullHandle, dm1)
                let myKey := computeSchedKey lim ng dm2
                let safeTyId := if okTe then tyId else nullHandle
                let safeValId := if okTe && okVe then valId else nullHandle
                let env3 := installConstWithMasks env2 cid key ckindDefn hKind (okTe && okVe)
                  (UInt32.ofNat lps.size) safeTyId safeValId hHeight 0 lim myKey capsBefore
                let lOff := tlp.size
                let lPool' := appendU32SliceLoop lps lps.size 0 tlp
                let fbBit : UInt32 := if okTe && okVe then 0 else taskFlagNeedsFallback
                let tFlags := taskFlagIsDefn ||| srcFlag ||| fbBit
                let ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ := env3
                let tasks' := tk3.pushTask cid lim capsBefore tFlags pOff pLen
                let env4 : ConIxEnv := ⟨el3, ex3, cs3, rr3, pt3, tasks', ck3, fl3⟩
                refreshExportCaps
                  ⟨s, hm, aa, pd, im, nuc, lim + (1 : UInt32), capsBefore, noc, nob,
                   nms, lv, pt, env4, ctx', limit', trie', c2, nlc0, uc2, ktc0,
                   tns.push ng, tlo.push (UInt32.ofNat lOff), tll.push (UInt32.ofNat lps.size),
                   lPool', tim.push im, tth.push tyA, tvh.push valA, prm, sr⟩

def processExportDefDecl (st : ExportLoadState) (fs : Array (Array UInt8 × JVal))
    (syntaxOnly : Bool) : ExportLoadState :=
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kHints, kSafety, kAll] then
        failExportReject
      else
        let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
        if !okHdr then failExportReject
        else match jObjGetNat? fs kValue with
        | none => failExportReject
        | some valExt =>
          match jObjGetStr? fs kSafety with
          | none => failExportReject
          | some saf =>
            let (okH, hintK, hKind, hHeight) := match jObjGet? fs kHints with
              | none => (true, ReducibilityHint.opaque, hintOpaque, (0 : UInt32))
              | some hv => parseHintVal hv
            let valSl := st.proofTbl.idMap.getSlot valExt
            if !okH || valSl == notFound32 then failExportReject
            else if syntaxOnly then st
            else if !eqBytesKey saf kSafe then markPhaseADeclined st
            else
              let key := st.names.keyOfSlot nmSl.toNat
              if keyIsCompilerTrustFO key || keyEqArr key sorryAxName ||
                 (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
                 keyListContainsFO reservedBasisNames key ||
                 keyIsProjFnShapeFO key then
                failExportReject
              else
                let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
                let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
                let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
                if stT == arenaReject then failExportReject
                else if stT == arenaDecline then markPhaseADeclined st
                else
                  let (stV, valE, valH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask valSl.toNat
                  if stV == arenaReject then failExportReject
                  else if stV == arenaDecline then markPhaseADeclined st
                  else
                    let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
                    let d : Declaration .anon := .defnDecl cvRaw valE hintK
                    let ng := st.names.nsGroup.getD nmSl.toNat 1
                    if !declAnchorOkFO d then
                      match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                          cvRaw st.nativeCache st.nativeLC st.nativeUC with
                      | .error _ => failExportReject
                      | .ok _ => markPhaseADeclined st
                    else if keyListContainsFO natOpNames key then
                      processExportDefNatOp st key cvRaw valE valH hintK ng
                    else
                      processExportDefOrdinary st key lps lpList tyE valE tyH valH hintK hKind hHeight ng valSl tySl taskFlagSrcExport

def certifyExportThmCore (st : ExportLoadState) (key : Key .anon) (lps : Array UInt32)
    (lpList : List Nat) (tyE : Expr .anon) (tyH : HExpr .anon) (ng pOff pLen srcFlag : UInt32) :
    ExportLoadState :=
  let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
  if !declAnchorOkFO (.thmDecl cvRaw (.bvar 0)) then
    match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
        cvRaw st.nativeCache st.nativeLC st.nativeUC with
    | .error _ => failExportReject
    | .ok _ => markPhaseADeclined st
  else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
          !hAllLevelParamsDefined lpList tyH then
    failExportReject
  else
    let (st1, cid) := ensureCidForKey st key
    let ⟨s, hm, aa, pd, im, nuc, lim, capsBefore, noc, nob, nms, lv, pt, ev0, nc0, nl0, nt0, nca0, nlc0, nucC0, ktc0,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st1
    let c0 := nca0.bumpIntern
    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC nc0 nl0 tyH c0
    if !tyResOk then failExportReject
    else
      let fastOpt := hThmFastAnnot? tyH
      let tyAnnRes : Ix.Kernel.CacheRes .anon :=
        match fastOpt with
        | some tyFast => .ok tyFast c0a
        | none => annotateCached exportPhaseAFuel nc0 false 0 tyH c0a
      match tyAnnRes with
      | .err => failExportReject
      | .ok tyA c1 =>
        if fastOpt.isNone && !hAllLevelParamsDefined lpList tyA then failExportReject
        else
          let (tyRawA, uc1) :=
            if fastOpt.isSome then (exprThmFastAnnot tyE, nucC0)
            else hUnliftIfChanged tyE tyH tyA nucC0
          let limit' := nl0 + 1
          let hci : HConstInfo .anon := .thmInfo ⟨key, lpList, tyA⟩ (HExpr.mkBVar 0)
          let ci : ConstantInfo .anon := .thmInfo ⟨key, lpList, tyRawA⟩ (.bvar 0)
          let ctx' := (nc0.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          let trie' := nt0.overlay ci
          let (okTe, env1, tyId, dm1) := internKernelHExprToEnv ktc0 lpList 16384 tyA ev0 0
          let myKey := computeSchedKey lim ng dm1
          let safeTyId := if okTe then tyId else nullHandle
          let env2 := installConstWithMasks env1 cid key ckindThm hintOpaque false
            (UInt32.ofNat lps.size) safeTyId nullHandle 0 0 lim myKey capsBefore
          let lOff := tlp.size
          let lPool' := appendU32SliceLoop lps lps.size 0 tlp
          let fbBit : UInt32 := if okTe then 0 else taskFlagNeedsFallback
          let tFlags := taskFlagIsThm ||| srcFlag ||| fbBit
          let ⟨el2, ex2, cs2, rr2, pt2, tk2, ck2, fl2⟩ := env2
          let tasks' := tk2.pushTask cid lim capsBefore tFlags pOff pLen
          let env3 : ConIxEnv := ⟨el2, ex2, cs2, rr2, pt2, tasks', ck2, fl2⟩
          refreshExportCaps
            ⟨s, hm, aa, pd, im, nuc, lim + (1 : UInt32), capsBefore, noc, nob,
             nms, lv, pt, env3, ctx', limit', trie', c1, nlc0, uc1, ktc0,
             tns.push ng, tlo.push (UInt32.ofNat lOff), tll.push (UInt32.ofNat lps.size),
             lPool', tim.push im, tth.push tyA, tvh.push HExpr.dummy, prm, sr⟩

def processExportThmDecl (st : ExportLoadState) (fs : Array (Array UInt8 × JVal))
    (syntaxOnly : Bool) : ExportLoadState :=
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kAll] then
        failExportReject
      else
        let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
        if !okHdr then failExportReject
        else match jObjGetNat? fs kValue with
        | none => failExportReject
        | some valExt =>
          let valSl := st.proofTbl.idMap.getSlot valExt
          if valSl == notFound32 then failExportReject
          else if syntaxOnly then st
          else
            let key := st.names.keyOfSlot nmSl.toNat
            if isReservedNonDefKey key ||
               (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
               keyListContainsFO reservedBasisNames key ||
               keyIsProjFnShapeFO key then
              failExportReject
            else
              let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
              let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
              let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
              if stT == arenaReject then failExportReject
              else if stT == arenaDecline then markPhaseADeclined st
              else
                let ng := st.names.nsGroup.getD nmSl.toNat 1
                certifyExportThmCore st key lps lpList tyE tyH ng valSl tySl taskFlagSrcExport

def certifyExportOpaqueTrustCore (st : ExportLoadState) (key : Key .anon) (lpList : List Nat)
    (cvRaw : ConstantVal .anon) (valH : HExpr .anon) (ng : UInt32) : ExportLoadState :=
  if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
     !hAllLevelParamsDefined lpList valH then
    failExportReject
  else match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
      cvRaw st.nativeCache st.nativeLC st.nativeUC with
    | .error _ => failExportReject
    | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
      let ⟨vRes, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
      if !vRes then failExportReject
      else match annotateCached exportPhaseAFuel st.nativeCtx false 0 valH c1a with
        | .err => failExportReject
        | .ok vA c2 =>
          match inferCached exportPhaseAFuel st.nativeCtx 0 vA c2 with
          | .err => failExportReject
          | .ok vty c3 =>
            match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vty tyH' c3 with
            | .err => failExportReject
            | .ok eq1 c4 =>
              if !eq1 then failExportReject
              else
                let elemTy : HExpr .anon :=
                  if keyEqArr key (.role .reduceBool) then HExpr.mkConst (.role .bool) []
                  else HExpr.mkConst (.role .nat) []
                let idLam := HExpr.mkLam elemTy (HExpr.mkBVar 0) { pw := .never }
                match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vA idLam c4 with
                | .err => markPhaseADeclined st
                | .ok eq2 c5 =>
                  if !eq2 then markPhaseADeclined st
                  else
                    let ci : ConstantInfo .anon := .axiomInfo cvA
                    let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
                    let startLim := st.declSeq
                    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, _, _, _, ktc,
                         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
                    let limit' := nl + 1
                    let ctx' := (nc.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                    let st1 : ExportLoadState :=
                      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev,
                       ctx', limit', nt.overlay ci, c5, lc1, uc1, ktc,
                       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
                    mirrorNativeConstList st1 [ci] startLim ng

def processExportOpaqueTrust (st : ExportLoadState) (key : Key .anon) (lps lpNums : Array UInt32)
    (lpList : List Nat) (cvRaw : ConstantVal .anon) (nmSl valSl : UInt32) : ExportLoadState :=
  if (anchorMismatch?FO cvRaw).isSome then markPhaseADeclined st
  else if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
    failExportReject
  else
    let (stV, _, valH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask valSl.toNat
    if stV == arenaReject then failExportReject
    else if stV == arenaDecline then markPhaseADeclined st
    else
      let ng := st.names.nsGroup.getD nmSl.toNat 1
      certifyExportOpaqueTrustCore st key lpList cvRaw valH ng

def certifyExportOpaqueOrdinaryCore (st : ExportLoadState) (key : Key .anon) (lps : Array UInt32)
    (lpList : List Nat) (cvRaw : ConstantVal .anon) (tyE : Expr .anon) (tyH : HExpr .anon)
    (ng pOff pLen srcFlag : UInt32) : ExportLoadState :=
  if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
     keyListContainsFO reservedBasisNames key ||
     keyIsProjFnShapeFO key then
    failExportReject
  else if !declAnchorOkFO (.opaqueDecl cvRaw (.bvar 0)) then
    match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
        cvRaw st.nativeCache st.nativeLC st.nativeUC with
    | .error _ => failExportReject
    | .ok _ => markPhaseADeclined st
  else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
          !hAllLevelParamsDefined lpList tyH then
    failExportReject
  else
    let (st1, cid) := ensureCidForKey st key
    let ⟨s, hm, aa, pd, im, nuc, lim, capsBefore, noc, nob, nms, lv, pt, ev0, nc0, nl0, nt0, nca0, nlc0, nucC0, ktc0,
         tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st1
    let c0 := nca0.bumpIntern
    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC nc0 nl0 tyH c0
    if !tyResOk then failExportReject
    else
      let tyAnnRes : Ix.Kernel.CacheRes .anon :=
        if !HExpr.hasBLP tyH then .ok tyH c0a
        else annotateCached exportPhaseAFuel nc0 false 0 tyH c0a
      match tyAnnRes with
      | .err => failExportReject
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lpList tyA then failExportReject
        else
          let (tyRawA, uc1) := hUnliftIfChanged tyE tyH tyA nucC0
          let limit' := nl0 + 1
          let hci : HConstInfo .anon := .axiomInfo ⟨key, lpList, tyA⟩
          let ci : ConstantInfo .anon := .axiomInfo ⟨key, lpList, tyRawA⟩
          let ctx' := (nc0.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          let trie' := nt0.overlay ci
          let (okTe, env1, tyId, dm1) := internKernelHExprToEnv ktc0 lpList 16384 tyA ev0 0
          let myKey := computeSchedKey lim ng dm1
          let safeTyId := if okTe then tyId else nullHandle
          let env2 := installConstWithMasks env1 cid key ckindOpaque hintOpaque false
            (UInt32.ofNat lps.size) safeTyId nullHandle 0 0 lim myKey capsBefore
          let lOff := tlp.size
          let lPool' := appendU32SliceLoop lps lps.size 0 tlp
          let fbBit : UInt32 := if okTe then 0 else taskFlagNeedsFallback
          let tFlags := taskFlagIsOpaque ||| srcFlag ||| fbBit
          let ⟨el2, ex2, cs2, rr2, pt2, tk2, ck2, fl2⟩ := env2
          let tasks' := tk2.pushTask cid lim capsBefore tFlags pOff pLen
          let env3 : ConIxEnv := ⟨el2, ex2, cs2, rr2, pt2, tasks', ck2, fl2⟩
          refreshExportCaps
            ⟨s, hm, aa, pd, im, nuc, lim + (1 : UInt32), capsBefore, noc, nob,
             nms, lv, pt, env3, ctx', limit', trie', c1, nlc0, uc1, ktc0,
             tns.push ng, tlo.push (UInt32.ofNat lOff), tll.push (UInt32.ofNat lps.size),
             lPool', tim.push im, tth.push tyA, tvh.push HExpr.dummy, prm, sr⟩

def processExportOpaqueOrdinary (st : ExportLoadState) (key : Key .anon) (lps : Array UInt32)
    (lpList : List Nat) (cvRaw : ConstantVal .anon) (tyE : Expr .anon) (tyH : HExpr .anon)
    (nmSl tySl valSl : UInt32) : ExportLoadState :=
  let ng := st.names.nsGroup.getD nmSl.toNat 1
  certifyExportOpaqueOrdinaryCore st key lps lpList cvRaw tyE tyH ng valSl tySl taskFlagSrcExport

def processExportOpaqueDecl (st : ExportLoadState) (fs : Array (Array UInt8 × JVal))
    (syntaxOnly : Bool) : ExportLoadState :=
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kIsUnsafe, kAll] then
        failExportReject
      else
        let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
        if !okHdr then failExportReject
        else match jObjGetNat? fs kValue with
        | none => failExportReject
        | some valExt =>
          match jObjGetBool? fs kIsUnsafe with
          | none => failExportReject
          | some isUns =>
            let valSl := st.proofTbl.idMap.getSlot valExt
            if valSl == notFound32 then failExportReject
            else if syntaxOnly then st
            else if isUns then markPhaseADeclined st
            else
              let key := st.names.keyOfSlot nmSl.toNat
              if keyIsCompilerTrustAxiomFO key || keyEqArr key sorryAxName ||
                 keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key then
                failExportReject
              else
                let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
                let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
                let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
                if stT == arenaReject then failExportReject
                else if stT == arenaDecline then markPhaseADeclined st
                else
                  let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
                  if keyIsCompilerTrustOpaqueFO key then
                    processExportOpaqueTrust st key lps lpNums lpList cvRaw nmSl valSl
                  else
                    processExportOpaqueOrdinary st key lps lpList cvRaw tyE tyH nmSl tySl valSl

def installCertifiedAxiom (st : ExportLoadState) (cvA : ConstantVal .anon) (tyH' : HExpr .anon)
    (c1 : CheckCache .anon) (lc1 : LiftCache .anon) (uc1 : UnliftCache .anon) (ng : UInt32) :
    ExportLoadState :=
  let ci : ConstantInfo .anon := .axiomInfo cvA
  let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
  let startLim := st.declSeq
  let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, _, _, _, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
  let limit' := nl + 1
  let ctx' := (nc.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
  let st1 : ExportLoadState :=
    ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev,
     ctx', limit', nt.overlay ci, c1, lc1, uc1, ktc,
     tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
  mirrorNativeConstList st1 [ci] startLim ng

def certifyExportAxiomCore (st : ExportLoadState) (key : Key .anon) (lpList : List Nat)
    (tyE : Expr .anon) (ng : UInt32) (checkDup : Bool := false) : ExportLoadState :=
  let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
  if keyEqArr key quotSoundName then
    if quotSoundAxiomCanonEqFO cvRaw then st else markPhaseADeclined st
  else if keyIsCompilerTrustAxiomFO key then
    if (anchorMismatch?FO cvRaw).isSome then markPhaseADeclined st
    else if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
      failExportReject
    else
      let prereqOk : Bool :=
        if keyEqArr key (.role .ofReduceBool) then
          (st.nativeCtx.indexedFind? st.nativeLimit (.role .reduceBool)).isSome
        else if keyEqArr key (.role .ofReduceNat) then
          (st.nativeCtx.indexedFind? st.nativeLimit (.role .reduceNat)).isSome
        else true
      if !prereqOk then markPhaseADeclined st
      else match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
          cvRaw st.nativeCache st.nativeLC st.nativeUC with
        | .error _ => failExportReject
        | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ => installCertifiedAxiom st cvA tyH' c1 lc1 uc1 ng
  else if checkDup && (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
    failExportReject
  else
    match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
        cvRaw st.nativeCache st.nativeLC st.nativeUC with
    | .error _ => failExportReject
    | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
      if hStdAxiomOk st.nativeCtx st.nativeLimit cvA then
        installCertifiedAxiom st cvA tyH' c1 lc1 uc1 ng
      else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then
        markPhaseADeclined st
      else if keyEqArr cvA.name sorryAxName then
        let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, _, _, _, ktc,
             tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩ := st
        ⟨s, hm, aa, pd, im ||| (1 : UInt32), nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt,
         c1, lc1, uc1, ktc, tns, tlo, tll, tlp, tim, tth, tvh, prm, sr⟩
      else if st.allowAxioms then
        installCertifiedAxiom st cvA tyH' c1 lc1 uc1 ng
      else
        markPhaseADeclined st

def processExportAxiomDecl (st : ExportLoadState) (fs : Array (Array UInt8 × JVal))
    (syntaxOnly : Bool) : ExportLoadState :=
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kIsUnsafe] then
        failExportReject
      else
        let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
        if !okHdr then failExportReject
        else match jObjGetBool? fs kIsUnsafe with
        | none => failExportReject
        | some isUns =>
          if syntaxOnly then st
          else if isUns then markPhaseADeclined st
          else
            let key := st.names.keyOfSlot nmSl.toNat
            if keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key ||
               keyIsCompilerTrustOpaqueFO key then
              failExportReject
            else
              let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
              let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
              let (stT, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
              if stT == arenaReject then failExportReject
              else if stT == arenaDecline then markPhaseADeclined st
              else
                let ng := st.names.nsGroup.getD nmSl.toNat 1
                certifyExportAxiomCore st key lpList tyE ng false

def processExportQuotDecl (st : ExportLoadState) (fs : Array (Array UInt8 × JVal))
    (syntaxOnly : Bool) : ExportLoadState :=
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kKind] then
        failExportReject
      else
        let (okHdr, nmSl, tySl, lps) := extractDeclHeader st fs
        if !okHdr then failExportReject
        else match jObjGetStr? fs kKind with
        | none => failExportReject
        | some kindBs =>
          match parseQuotKind kindBs with
          | none => failExportReject
          | some qk =>
            if syntaxOnly then st
            else
              let key := st.names.keyOfSlot nmSl.toNat
              let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
              let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
              let (stT, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
              if stT == arenaReject then failExportReject
              else if stT == arenaDecline then markPhaseADeclined st
              else
                let cv : ConstantVal .anon := ⟨key, lpList, tyE⟩
                if !quotPinHitFO qk cv then failExportReject
                else match qk with
                  | .type =>
                    if !hOptIsEqA (st.nativeCtx.indexedFind? st.nativeLimit eqName) then
                      markPhaseADeclined st
                    else
                      let ng := st.names.nsGroup.getD nmSl.toNat 1
                      installBasisAndMirror st .quotK st.nativeCache st.nativeLC st.declSeq ng
                  | .ctor | .lift | .ind | .sound => st

def processExportDeclBody (st : ExportLoadState) (tag : Array UInt8) (body : JVal)
    (syntaxOnly : Bool := false) : ExportLoadState :=
  match jValToObj? body with
  | some fs =>
    if eqBytesKey tag kDef then processExportDefDecl st fs syntaxOnly
    else if eqBytesKey tag kThm then processExportThmDecl st fs syntaxOnly
    else if eqBytesKey tag kOpaque then processExportOpaqueDecl st fs syntaxOnly
    else if eqBytesKey tag kAxiom then processExportAxiomDecl st fs syntaxOnly
    else if eqBytesKey tag kQuot then processExportQuotDecl st fs syntaxOnly
    else if eqBytesKey tag kInductive then
      if !jObjKeysAllowedAndNodup fs #[kTypes, kCtors, kRecs, kAll, kIsUnsafe] then
        failExportReject
      else match jObjGetArr? fs kTypes with
      | none => failExportReject
      | some tys =>
        match jObjGetArr? fs kCtors with
        | none => failExportReject
        | some ctors =>
          match jObjGetArr? fs kRecs with
          | none => failExportReject
          | some recs => processExportInductive st tys ctors recs syntaxOnly
    else failExportReject
  | none => failExportReject

def processExportDeclGo (st : ExportLoadState) (tag : Array UInt8) (body : JVal)
    (syntaxOnly : Bool) : Nat → ExportLoadState
  | 0 => processExportDeclBody st tag body syntaxOnly
  | r + 1 => processExportDeclGo st tag body syntaxOnly r

@[inline] def processExportDecl (st : ExportLoadState) (tag : Array UInt8) (body : JVal)
    (syntaxOnly : Bool := false) : ExportLoadState :=
  processExportDeclGo st tag body syntaxOnly 0

/-! ## Zero-AST Canonical Byte Fast-Path (`lean4export 3.1.0`) + Streaming Line Loop -/

@[inline] def matchByteAt (bs : Array UInt8) (endPos pos : Nat) (b0 : UInt8) : Bool :=
  Nat.blt pos endPos && bs.getD pos 0 == b0

@[inline] def matchB2 (bs : Array UInt8) (endPos pos : Nat) (b0 b1 : UInt8) : Bool :=
  Nat.ble (pos + 2) endPos && bs.getD pos 0 == b0 && bs.getD (pos + 1) 0 == b1

@[inline] def matchB4 (bs : Array UInt8) (endPos pos : Nat) (b0 b1 b2 b3 : UInt8) : Bool :=
  Nat.ble (pos + 4) endPos &&
  bs.getD pos 0 == b0 && bs.getD (pos + 1) 0 == b1 &&
  bs.getD (pos + 2) 0 == b2 && bs.getD (pos + 3) 0 == b3

def matchCommaIeCloseGo (bs : Array UInt8) (endPos pos : Nat) : Nat → Bool × Nat
  | 0 =>
    -- matches `},"ie":<N>}` up to `endPos`
    if matchB4 bs endPos pos 0x7D 0x2C 0x22 0x69 &&
       matchB4 bs endPos (pos + 4) 0x65 0x22 0x3A (bs.getD (pos + 7) 0) then
      let (okN, extId, p1) := parseJsonNat bs endPos (pos + 7)
      if okN && Nat.beq (p1 + 1) endPos && bs.getD p1 0 == 0x7D then (true, extId)
      else (false, 0)
    else (false, 0)
  | r + 1 => matchCommaIeCloseGo bs endPos pos r

@[inline] def matchCommaIeClose (bs : Array UInt8) (endPos pos : Nat) : Bool × Nat :=
  matchCommaIeCloseGo bs endPos pos 0

/-- Parse `{"binderInfo":"<simple>","body":<B>,"name":<M>,"type":<T>}` starting after `{"binderInfo":`. -/
def parseFastBinderTailGo (bs : Array UInt8) (endPos pos : Nat) : Nat → Bool × Nat × Nat × Nat × Nat
  | 0 =>
    let (okBi, _, _, p1) := parseSimpleJsonStr bs endPos pos
    if !okBi then (false, 0, 0, 0, 0)
    else if !(matchB4 bs endPos p1 0x2C 0x22 0x62 0x6F && matchB4 bs endPos (p1 + 4) 0x64 0x79 0x22 0x3A) then
      (false, 0, 0, 0, 0)
    else
      let (okB, bd, p2) := parseJsonNat bs endPos (p1 + 8)
      if !okB || !(matchB4 bs endPos p2 0x2C 0x22 0x6E 0x61 && matchB4 bs endPos (p2 + 4) 0x6D 0x65 0x22 0x3A) then
        (false, 0, 0, 0, 0)
      else
        let (okM, nm, p3) := parseJsonNat bs endPos (p2 + 8)
        if !okM || !(matchB4 bs endPos p3 0x2C 0x22 0x74 0x79 && matchB4 bs endPos (p3 + 4) 0x70 0x65 0x22 0x3A) then
          (false, 0, 0, 0, 0)
        else
          let (okT, ty, p4) := parseJsonNat bs endPos (p3 + 8)
          if !okT then (false, 0, 0, 0, 0)
          else (true, nm, ty, bd, p4)
  | r + 1 => parseFastBinderTailGo bs endPos pos r

@[inline] def parseFastBinderTail (bs : Array UInt8) (endPos pos : Nat) : Bool × Nat × Nat × Nat × Nat :=
  parseFastBinderTailGo bs endPos pos 0

def parseFastLvlUsLoop (lvls : ExportLevelTable) (bs : Array UInt8) (endPos : Nat) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32 × Nat
  | 0, pos, acc => (false, acc, pos)
  | rem + 1, pos, acc =>
    let (okN, uExt, p1) := parseJsonNat bs endPos pos
    if !okN then (false, acc, p1)
    else
      let uSl := lvls.idMap.getSlot uExt
      if uSl == notFound32 then (false, acc, p1)
      else
        let acc1 := acc.push uSl
        if matchByteAt bs endPos p1 0x5D then (true, acc1, p1 + 1)
        else if matchByteAt bs endPos p1 0x2C then parseFastLvlUsLoop lvls bs endPos rem (p1 + 1) acc1
        else (false, acc1, p1)

def tryFastExportIeLamGo (st : ExportLoadState) (bs : Array UInt8) (endPos pAfterId extId : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs endPos pAfterId 0x2C 0x22 0x6C 0x61 &&
       matchB4 bs endPos (pAfterId + 4) 0x6D 0x22 0x3A 0x7B &&
       matchB4 bs endPos (pAfterId + 8) 0x22 0x62 0x69 0x6E &&
       matchB4 bs endPos (pAfterId + 12) 0x64 0x65 0x72 0x49 &&
       matchB4 bs endPos (pAfterId + 16) 0x6E 0x66 0x6F 0x22 &&
       matchByteAt bs endPos (pAfterId + 20) 0x3A then
      let (okT, nm, ty, bd, pEnd) := parseFastBinderTail bs endPos (pAfterId + 21)
      if !okT || !Nat.beq (pEnd + 2) endPos || !matchB2 bs endPos pEnd 0x7D 0x7D then (false, st)
      else
        let nmSl := st.names.idMap.getSlot nm
        let tySl := st.proofTbl.idMap.getSlot ty
        let bdSl := st.proofTbl.idMap.getSlot bd
        if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then (false, st)
        else (true, bindExprNodeSt st extId 4 tySl bdSl)
    else (false, st)
  | r + 1 => tryFastExportIeLamGo st bs endPos pAfterId extId r

def tryFastExportIeLetGo (st : ExportLoadState) (bs : Array UInt8) (endPos pAfterId extId : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs endPos pAfterId 0x2C 0x22 0x6C 0x65 &&
       matchB4 bs endPos (pAfterId + 4) 0x74 0x45 0x22 0x3A &&
       matchB4 bs endPos (pAfterId + 8) 0x7B 0x22 0x62 0x6F &&
       matchB4 bs endPos (pAfterId + 12) 0x64 0x79 0x22 0x3A then
      let (okB, bd, p1) := parseJsonNat bs endPos (pAfterId + 16)
      if !okB || !(matchB4 bs endPos p1 0x2C 0x22 0x6E 0x61 && matchB4 bs endPos (p1 + 4) 0x6D 0x65 0x22 0x3A) then
        (false, st)
      else
        let (okM, nm, p2) := parseJsonNat bs endPos (p1 + 8)
        if !okM || !(matchB4 bs endPos p2 0x2C 0x22 0x6E 0x6F && matchB4 bs endPos (p2 + 4) 0x6E 0x64 0x65 0x70 &&
                     matchB2 bs endPos (p2 + 8) 0x22 0x3A) then (false, st)
        else
          let pNd := p2 + 10
          let (okNd, p3) :=
            if matchB4 bs endPos pNd 0x74 0x72 0x75 0x65 then (true, pNd + 4)
            else if matchB4 bs endPos pNd 0x66 0x61 0x6C 0x73 && matchByteAt bs endPos (pNd + 4) 0x65 then
              (true, pNd + 5)
            else (false, pNd)
          if !okNd || !(matchB4 bs endPos p3 0x2C 0x22 0x74 0x79 && matchB4 bs endPos (p3 + 4) 0x70 0x65 0x22 0x3A) then
            (false, st)
          else
            let (okT, ty, p4) := parseJsonNat bs endPos (p3 + 8)
            if !okT || !(matchB4 bs endPos p4 0x2C 0x22 0x76 0x61 && matchB4 bs endPos (p4 + 4) 0x6C 0x75 0x65 0x22 &&
                         matchByteAt bs endPos (p4 + 8) 0x3A) then (false, st)
            else
              let (okV, vl, p5) := parseJsonNat bs endPos (p4 + 9)
              if !okV || !Nat.beq (p5 + 2) endPos || !matchB2 bs endPos p5 0x7D 0x7D then (false, st)
              else
                let nmSl := st.names.idMap.getSlot nm
                let tySl := st.proofTbl.idMap.getSlot ty
                let vlSl := st.proofTbl.idMap.getSlot vl
                let bdSl := st.proofTbl.idMap.getSlot bd
                if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || bdSl == notFound32 then
                  (false, st)
                else (true, bindExprLetSt st extId tySl vlSl bdSl)
    else (false, st)
  | r + 1 => tryFastExportIeLetGo st bs endPos pAfterId extId r

def tryFastExportIeProjGo (st : ExportLoadState) (bs : Array UInt8) (endPos pAfterId extId : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs endPos pAfterId 0x2C 0x22 0x70 0x72 &&
       matchB4 bs endPos (pAfterId + 4) 0x6F 0x6A 0x22 0x3A &&
       matchB4 bs endPos (pAfterId + 8) 0x7B 0x22 0x69 0x64 &&
       matchB2 bs endPos (pAfterId + 12) 0x78 0x22 &&
       matchByteAt bs endPos (pAfterId + 14) 0x3A then
      let (okI, fIdx, p1) := parseJsonNat bs endPos (pAfterId + 15)
      if !okI || !(matchB4 bs endPos p1 0x2C 0x22 0x73 0x74 && matchB4 bs endPos (p1 + 4) 0x72 0x75 0x63 0x74 &&
                   matchB2 bs endPos (p1 + 8) 0x22 0x3A) then (false, st)
      else
        let (okS, sub, p2) := parseJsonNat bs endPos (p1 + 10)
        if !okS || !(matchB4 bs endPos p2 0x2C 0x22 0x74 0x79 && matchB4 bs endPos (p2 + 4) 0x70 0x65 0x4E 0x61 &&
                     matchB4 bs endPos (p2 + 8) 0x6D 0x65 0x22 0x3A) then (false, st)
        else
          let (okT, tnm, p3) := parseJsonNat bs endPos (p2 + 12)
          if !okT || !Nat.beq (p3 + 2) endPos || !matchB2 bs endPos p3 0x7D 0x7D then (false, st)
          else
            let tnmSl := st.names.idMap.getSlot tnm
            let subSl := st.proofTbl.idMap.getSlot sub
            if tnmSl == notFound32 || subSl == notFound32 then (false, st)
            else if Nat.ble 4294967296 fIdx then (true, failExportReject)
            else (true, bindExprProjSt st extId tnmSl (UInt32.ofNat fIdx) subSl)
    else (false, st)
  | r + 1 => tryFastExportIeProjGo st bs endPos pAfterId extId r

def tryFastExportIeSortGo (st : ExportLoadState) (bs : Array UInt8) (endPos pAfterId extId : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs endPos pAfterId 0x2C 0x22 0x73 0x6F &&
       matchB4 bs endPos (pAfterId + 4) 0x72 0x74 0x22 0x3A then
      let (okU, u, p1) := parseJsonNat bs endPos (pAfterId + 8)
      if !okU || !Nat.beq (p1 + 1) endPos || !matchByteAt bs endPos p1 0x7D then (false, st)
      else
        let uSl := st.levels.idMap.getSlot u
        if uSl == notFound32 then (false, st)
        else (true, bindExprNodeSt st extId 1 uSl 0)
    else (false, st)
  | r + 1 => tryFastExportIeSortGo st bs endPos pAfterId extId r

def tryFastExportIeAfterIdGo (st : ExportLoadState) (bs : Array UInt8) (endPos pAfterId extId : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if st.proofTbl.idMap.getSlot extId != notFound32 || !Nat.blt (pAfterId + 4) endPos then (false, st)
    else
      let c2 := bs.getD (pAfterId + 2) 0
      if c2 == 0x6C then
        let c3 := bs.getD (pAfterId + 3) 0
        if c3 == 0x61 then tryFastExportIeLamGo st bs endPos pAfterId extId 0
        else if c3 == 0x65 then tryFastExportIeLetGo st bs endPos pAfterId extId 0
        else (false, st)
      else if c2 == 0x70 then tryFastExportIeProjGo st bs endPos pAfterId extId 0
      else if c2 == 0x73 then tryFastExportIeSortGo st bs endPos pAfterId extId 0
      else (false, st)
  | r + 1 => tryFastExportIeAfterIdGo st bs endPos pAfterId extId r

def tryFastExportAppGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs lineEnd (s + 2) 0x61 0x70 0x70 0x22 &&
       matchB4 bs lineEnd (s + 6) 0x3A 0x7B 0x22 0x61 &&
       matchB4 bs lineEnd (s + 10) 0x72 0x67 0x22 0x3A then
      let (okA, aExt, p1) := parseJsonNat bs lineEnd (s + 14)
      if !okA || !(matchB4 bs lineEnd p1 0x2C 0x22 0x66 0x6E && matchB2 bs lineEnd (p1 + 4) 0x22 0x3A) then
        (false, st)
      else
        let (okF, fExt, p2) := parseJsonNat bs lineEnd (p1 + 6)
        if !okF then (false, st)
        else
          let (okIe, extId) := matchCommaIeClose bs lineEnd p2
          if !okIe || st.proofTbl.idMap.getSlot extId != notFound32 then (false, st)
          else
            let fSl := st.proofTbl.idMap.getSlot fExt
            let aSl := st.proofTbl.idMap.getSlot aExt
            if fSl == notFound32 || aSl == notFound32 then (false, st)
            else (true, bindExprNodeSt st extId 3 fSl aSl)
    else (false, st)
  | r + 1 => tryFastExportAppGo st bs s lineEnd r

def tryFastExportNameGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB2 bs lineEnd (s + 4) 0x22 0x3A then
      let (okId, extId, p1) := parseJsonNat bs lineEnd (s + 6)
      if !okId || st.names.idMap.getSlot extId != notFound32 then (false, st)
      else if matchB4 bs lineEnd p1 0x2C 0x22 0x73 0x74 &&
              matchB4 bs lineEnd (p1 + 4) 0x72 0x22 0x3A 0x7B &&
              matchB4 bs lineEnd (p1 + 8) 0x22 0x70 0x72 0x65 &&
              matchB2 bs lineEnd (p1 + 12) 0x22 0x3A then
        let (okP, preExt, p2) := parseJsonNat bs lineEnd (p1 + 14)
        if !okP || !(matchB4 bs lineEnd p2 0x2C 0x22 0x73 0x74 &&
                     matchB2 bs lineEnd (p2 + 4) 0x72 0x22 &&
                     matchByteAt bs lineEnd (p2 + 6) 0x3A) then (false, st)
        else
          let (okS, stOff, stLen, p3) := parseSimpleJsonStr bs lineEnd (p2 + 7)
          if !okS || !Nat.beq (p3 + 2) lineEnd || !matchB2 bs lineEnd p3 0x7D 0x7D then (false, st)
          else if st.names.idMap.getSlot preExt == notFound32 then (false, st)
          else (true, bindNameStrSt st extId preExt (bsSliceU8 bs stOff stLen))
      else if matchB4 bs lineEnd p1 0x2C 0x22 0x6E 0x75 &&
              matchB4 bs lineEnd (p1 + 4) 0x6D 0x22 0x3A 0x7B &&
              matchB4 bs lineEnd (p1 + 8) 0x22 0x70 0x72 0x65 &&
              matchB2 bs lineEnd (p1 + 12) 0x22 0x3A then
        let (okP, preExt, p2) := parseJsonNat bs lineEnd (p1 + 14)
        if !okP || !(matchB4 bs lineEnd p2 0x2C 0x22 0x69 0x22 &&
                     matchByteAt bs lineEnd (p2 + 4) 0x3A) then (false, st)
        else
          let (okV, nv, p3) := parseJsonNat bs lineEnd (p2 + 5)
          if !okV || !Nat.beq (p3 + 2) lineEnd || !matchB2 bs lineEnd p3 0x7D 0x7D then (false, st)
          else if st.names.idMap.getSlot preExt == notFound32 then (false, st)
          else (true, bindNameNumSt st extId preExt nv)
      else (false, st)
    else (false, st)
  | r + 1 => tryFastExportNameGo st bs s lineEnd r

def tryFastExportLevelGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB2 bs lineEnd (s + 4) 0x22 0x3A then
      let (okId, extId, p1) := parseJsonNat bs lineEnd (s + 6)
      if !okId || st.levels.idMap.getSlot extId != notFound32 then (false, st)
      else if matchB4 bs lineEnd p1 0x2C 0x22 0x73 0x75 &&
              matchB4 bs lineEnd (p1 + 4) 0x63 0x63 0x22 0x3A then
        let (okA, aExt, p2) := parseJsonNat bs lineEnd (p1 + 8)
        if !okA || !Nat.beq (p2 + 1) lineEnd || !matchByteAt bs lineEnd p2 0x7D then (false, st)
        else
          let aSl := st.levels.idMap.getSlot aExt
          if aSl == notFound32 then (false, st)
          else (true, bindLevelSt st extId 1 aSl 0)
      else if matchB4 bs lineEnd p1 0x2C 0x22 0x70 0x61 &&
              matchB4 bs lineEnd (p1 + 4) 0x72 0x61 0x6D 0x22 &&
              matchByteAt bs lineEnd (p1 + 8) 0x3A then
        let (okM, nmExt, p2) := parseJsonNat bs lineEnd (p1 + 9)
        if !okM || !Nat.beq (p2 + 1) lineEnd || !matchByteAt bs lineEnd p2 0x7D then (false, st)
        else
          let nmSl := st.names.idMap.getSlot nmExt
          if nmSl == notFound32 then (false, st)
          else (true, bindLevelSt st extId 4 nmSl 0)
      else (false, st)
    else (false, st)
  | r + 1 => tryFastExportLevelGo st bs s lineEnd r

def tryFastExportForallGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs lineEnd (s + 2) 0x66 0x6F 0x72 0x61 &&
       matchB4 bs lineEnd (s + 6) 0x6C 0x6C 0x45 0x22 &&
       matchB4 bs lineEnd (s + 10) 0x3A 0x7B 0x22 0x62 &&
       matchB4 bs lineEnd (s + 14) 0x69 0x6E 0x64 0x65 &&
       matchB4 bs lineEnd (s + 18) 0x72 0x49 0x6E 0x66 &&
       matchB2 bs lineEnd (s + 22) 0x6F 0x22 &&
       matchByteAt bs lineEnd (s + 24) 0x3A then
      let (okT, nm, ty, bd, pEnd) := parseFastBinderTail bs lineEnd (s + 25)
      if !okT then (false, st)
      else
        let (okIe, extId) := matchCommaIeClose bs lineEnd pEnd
        if !okIe || st.proofTbl.idMap.getSlot extId != notFound32 then (false, st)
        else
          let nmSl := st.names.idMap.getSlot nm
          let tySl := st.proofTbl.idMap.getSlot ty
          let bdSl := st.proofTbl.idMap.getSlot bd
          if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then (false, st)
          else (true, bindExprNodeSt st extId 5 tySl bdSl)
    else (false, st)
  | r + 1 => tryFastExportForallGo st bs s lineEnd r

def tryFastExportConstGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs lineEnd (s + 2) 0x63 0x6F 0x6E 0x73 &&
       matchB4 bs lineEnd (s + 6) 0x74 0x22 0x3A 0x7B &&
       matchB4 bs lineEnd (s + 10) 0x22 0x6E 0x61 0x6D &&
       matchB2 bs lineEnd (s + 14) 0x65 0x22 &&
       matchByteAt bs lineEnd (s + 16) 0x3A then
      let (okM, nmExt, p1) := parseJsonNat bs lineEnd (s + 17)
      if !okM || !(matchB4 bs lineEnd p1 0x2C 0x22 0x75 0x73 &&
                   matchB2 bs lineEnd (p1 + 4) 0x22 0x3A &&
                   matchByteAt bs lineEnd (p1 + 6) 0x5B) then (false, st)
      else
        let pUs := p1 + 7
        let (okUs, us, p2) :=
          if matchByteAt bs lineEnd pUs 0x5D then (true, emptyU32 0, pUs + 1)
          else parseFastLvlUsLoop st.levels bs lineEnd 64 pUs (emptyU32 4)
        if !okUs then (false, st)
        else
          let (okIe, extId) := matchCommaIeClose bs lineEnd p2
          if !okIe || st.proofTbl.idMap.getSlot extId != notFound32 then (false, st)
          else
            let nmSl := st.names.idMap.getSlot nmExt
            if nmSl == notFound32 then (false, st)
            else (true, bindExprConstSt st extId nmSl us)
    else (false, st)
  | r + 1 => tryFastExportConstGo st bs s lineEnd r

def tryFastExportBVarGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 =>
    if matchB4 bs lineEnd (s + 2) 0x62 0x76 0x61 0x72 &&
       matchB2 bs lineEnd (s + 6) 0x22 0x3A then
      let (okB, bv, p1) := parseJsonNat bs lineEnd (s + 8)
      if !okB || !(matchB4 bs lineEnd p1 0x2C 0x22 0x69 0x65 && matchB2 bs lineEnd (p1 + 4) 0x22 0x3A) then
        (false, st)
      else
        let (okId, extId, p2) := parseJsonNat bs lineEnd (p1 + 6)
        if !okId || !Nat.beq (p2 + 1) lineEnd || !matchByteAt bs lineEnd p2 0x7D then (false, st)
        else if st.proofTbl.idMap.getSlot extId != notFound32 then (false, st)
        else if Nat.ble 4294967296 bv then (true, failExportReject)
        else (true, bindExprNodeSt st extId 0 (UInt32.ofNat bv) 0)
    else (false, st)
  | r + 1 => tryFastExportBVarGo st bs s lineEnd r

/-- Zero-AST canonical byte fast-path for `lean4export 3.1.0` `in`, `il`, `ie` records
(covering `99.2%+` of lines in `InitStd.ndjson` with zero `JVal`/key allocations!).
Dispatches to compact 0-step recursive per-record helpers so every global stays tiny
in `IxCC` ANF (`< 400` nodes, `0` unshrunk closure residue). -/
def tryFastExportLineBody (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Bool × ExportLoadState :=
  if !Nat.blt (s + 8) lineEnd || bs.getD s 0 != 0x7B || bs.getD (s + 1) 0 != 0x22 then
    (false, st)
  else
    let b2 := bs.getD (s + 2) 0
    if b2 == 0x61 then tryFastExportAppGo st bs s lineEnd 0
    else if b2 == 0x69 then
      let b3 := bs.getD (s + 3) 0
      if b3 == 0x65 then
        if matchB2 bs lineEnd (s + 4) 0x22 0x3A then
          let (okId, extId, p1) := parseJsonNat bs lineEnd (s + 6)
          if !okId then (false, st)
          else tryFastExportIeAfterIdGo st bs lineEnd p1 extId 0
        else (false, st)
      else if b3 == 0x6E then tryFastExportNameGo st bs s lineEnd 0
      else if b3 == 0x6C then tryFastExportLevelGo st bs s lineEnd 0
      else (false, st)
    else if b2 == 0x66 then tryFastExportForallGo st bs s lineEnd 0
    else if b2 == 0x63 then tryFastExportConstGo st bs s lineEnd 0
    else if b2 == 0x62 then tryFastExportBVarGo st bs s lineEnd 0
    else (false, st)

def tryFastExportLineGo (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Nat → Bool × ExportLoadState
  | 0 => tryFastExportLineBody st bs s lineEnd
  | r + 1 => tryFastExportLineGo st bs s lineEnd r

@[inline] def tryFastExportLine (st : ExportLoadState) (bs : Array UInt8) (s lineEnd : Nat) :
    Bool × ExportLoadState :=
  tryFastExportLineGo st bs s lineEnd 0

/-- Process one NDJSON line `bs[lineStart .. lineEnd)`: rejects blank lines (`blank_line_*`),
attempts the zero-AST canonical byte fast-path (`in`/`il`/`ie`), and falls back seamlessly
to exact `parseJsonLineExact`. -/
def processExportLineBody (st : ExportLoadState) (bs : Array UInt8) (lineStart lineEnd : Nat) :
    ExportLoadState :=
  if st.status != arenaAccept then st
  else
    let s := skipWs bs lineEnd lineStart
    if Nat.ble lineEnd s then failExportReject
    else if st.hasMeta then
      let (hit, stFast) := tryFastExportLine st bs s lineEnd
      if hit then stFast
      else
        let (okJ, jv) := parseJsonLineExact bs s lineEnd
        if !okJ then failExportReject
        else match jValToObj? jv with
          | none => failExportReject
          | some fs =>
            if (jObjGet? fs kIn).isSome then processExportNameObj stFast fs
            else if (jObjGet? fs kIl).isSome then processExportLevelObj stFast fs
            else if (jObjGet? fs kIe).isSome then processExportExprObj stFast fs
            else if Nat.beq fs.size 1 then
              let (tag, body) := fs.getD 0 (emptyU8 0, .jNull)
              if eqBytesKey tag kMeta then failExportReject
              else processExportDecl stFast tag body stFast.phaseADeclined
            else failExportReject
    else
      let (okJ, jv) := parseJsonLineExact bs s lineEnd
      if !okJ then failExportReject
      else match jValToObj? jv with
        | none => failExportReject
        | some fs =>
          if Nat.beq fs.size 1 then
            let (tag, body) := fs.getD 0 (emptyU8 0, .jNull)
            if eqBytesKey tag kMeta then processExportMeta st body
            else failExportReject
          else failExportReject

def processExportLineGo (st : ExportLoadState) (bs : Array UInt8) (lineStart lineEnd : Nat) :
    Nat → ExportLoadState
  | 0 => processExportLineBody st bs lineStart lineEnd
  | r + 1 => processExportLineGo st bs lineStart lineEnd r

@[inline] def processExportLine (st : ExportLoadState) (bs : Array UInt8) (lineStart lineEnd : Nat) :
    ExportLoadState :=
  processExportLineGo st bs lineStart lineEnd 0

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

/-- Finalize a completed `ExportLoadState` (checks `hasMeta`, appends deferred Phase-A
decline sentinel if `phaseADeclined`, builds identity stream permutation `perm`). -/
def finalizeExportLoadState (st1 : ExportLoadState) : ExportLoadState :=
  if !Nat.beq st1.status.toNat 0 then st1
  else if !st1.hasMeta then failExportReject
  else if st1.phaseADeclined then
    if Nat.beq st1.env.tasks.size 0 then
      failExportDecline
    else
      let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
           tns, tlo, tll, tlp, tim, tth, tvh, _, sr⟩ := st1
      let ⟨el, ex, cs, rr, ptb, tk, ck, fl⟩ := ev
      let tasks' := tk.pushTask 0 ds cc taskFlagPhaseADecline 0 0
      let permId := mkSeqU32Loop tasks'.size 0 (emptyU32 tasks'.size)
      ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt,
       ⟨el, ex, cs, rr, ptb, tasks', ck, fl⟩, nc, nl, nt, nca, nlc, nucC, ktc,
       tns, tlo, tll, tlp, tim, tth, tvh, permId, sr⟩
  else
    let nTasks := st1.env.tasks.size
    let permId := mkSeqU32Loop nTasks 0 (emptyU32 nTasks)
    let ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
         tns, tlo, tll, tlp, tim, tth, tvh, _, sr⟩ := st1
    ⟨s, hm, aa, pd, im, nuc, ds, cc, noc, nob, nms, lv, pt, ev, nc, nl, nt, nca, nlc, nucC, ktc,
     tns, tlo, tll, tlp, tim, tth, tvh, permId, sr⟩

/-- Append `chunk[off .. off + len)` onto `carry` linearly (strict RC=1). -/
def appendSliceU8Loop (chunk : Array UInt8) (off len : Nat) :
    Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble len i then acc
    else appendSliceU8Loop chunk off len rem (i + 1) (acc.push ((chunk.getD (off + i) (0 : UInt8)) ||| (0 : UInt8)))

/-- Feed complete `\n`-terminated lines from `chunk[pos..endPos)` into `st`, returning
`(st', trailingIncompleteLine)` with zero unbounded raw-byte buffering! -/
def feedExportChunkLoop (chunk : Array UInt8) (endPos : Nat) :
    Nat → Nat → ExportLoadState → ExportLoadState × Array UInt8
  | 0, pos, st => (st, bsSliceU8 chunk pos (endPos - pos))
  | rem + 1, pos, st =>
    if st.status != arenaAccept || Nat.ble endPos pos then (st, emptyU8 0)
    else
      let le := scanLineEndLoop chunk endPos (endPos - pos) pos
      if Nat.ble endPos le then
        -- No `\n` before end of chunk: save incomplete trailing fragment in `carry`
        (st, bsSliceU8 chunk pos (endPos - pos))
      else
        let leTrim :=
          if Nat.blt pos le && chunk.getD (le - 1) (0 : UInt8) == (0x0D : UInt8) then le - 1 else le
        let st1 := processExportLine st chunk pos leTrim
        feedExportChunkLoop chunk endPos rem (le + 1) st1

/-- Incrementally ingest one chunk of raw NDJSON bytes `chunk` (from `ConIxNativeElf`
`1 MiB` framed streaming) into `(st, carry)` without accumulating raw bytes across chunks! -/
def feedExportChunkBytes (st : ExportLoadState) (carry : Array UInt8) (chunk : Array UInt8) :
    ExportLoadState × Array UInt8 :=
  let cLen := chunk.size
  if st.status != arenaAccept then (st, emptyU8 0)
  else if Nat.beq cLen 0 then (st, carry)
  else if Nat.beq carry.size 0 then
    let (st1, carry1) := feedExportChunkLoop chunk cLen (cLen + 1) 0 st
    let st2 := if st1.status == arenaAccept then setStStreamRecv st1 (st1.streamRecv + cLen) else st1
    (st2, carry1)
  else
    let firstNl := scanLineEndLoop chunk cLen cLen 0
    if Nat.ble cLen firstNl then
      -- Entire chunk had no `\n`: append chunk to `carry` (still a single line)
      let carry1 := appendSliceU8Loop chunk 0 cLen cLen 0 carry
      (setStStreamRecv st (st.streamRecv + cLen), carry1)
    else
      -- Complete the carried line across the chunk boundary, then stream the rest of `chunk`
      let lineFull := appendSliceU8Loop chunk 0 firstNl firstNl 0 carry
      let leTrim :=
        if Nat.blt 0 lineFull.size && lineFull.getD (lineFull.size - 1) (0 : UInt8) == (0x0D : UInt8) then
          lineFull.size - 1
        else lineFull.size
      let st1 := processExportLine st lineFull 0 leTrim
      if st1.status != arenaAccept then (st1, emptyU8 0)
      else
        let (st2, carry2) := feedExportChunkLoop chunk cLen (cLen - firstNl + 1) (firstNl + 1) st1
        let st3 := if st2.status == arenaAccept then setStStreamRecv st2 (st2.streamRecv + cLen) else st2
        (st3, carry2)

/-- Flush trailing incomplete line `carry` at EOF and finalize `ExportLoadState`. -/
def finishExportStream (st : ExportLoadState) (carry : Array UInt8) : ExportLoadState :=
  if st.status != arenaAccept then st
  else
    let st1 :=
      if Nat.beq carry.size 0 then st
      else
        let leTrim :=
          if carry.getD (carry.size - 1) (0 : UInt8) == (0x0D : UInt8) then carry.size - 1
          else carry.size
        processExportLine st carry 0 leTrim
    finalizeExportLoadState st1

/-- Top-level `lean4export` `3.1.0`/`3.2.0` NDJSON Phase-A loader.
Returns `ExportLoadState` with `status ∈ {0=ACCEPT, 1=REJECT, 2=DECLINE}`,
verified `nativeCtx`/`nativeTrie`, and stream-ordered `env.tasks` (monotone `declSeq`
guarantees exact first-failure verdicts and zero `CheckCache` limit-regression resets!). -/
def loadExportBytesBody (bs : Array UInt8) (allowAxioms : Bool := false) : ExportLoadState :=
  let st0 := ExportLoadState.mkInit allowAxioms (Nat.blt bs.size 4096)
  if Nat.beq bs.size 0 then st0
  else
    let st1 := loadExportLinesLoop bs bs.size (bs.size + 1) 0 st0
    finalizeExportLoadState st1

def loadExportBytesGo (bs : Array UInt8) (allowAxioms : Bool) : Nat → ExportLoadState
  | 0 => loadExportBytesBody bs allowAxioms
  | r + 1 => loadExportBytesGo bs allowAxioms r

@[inline] def loadExportBytes (bs : Array UInt8) (allowAxioms : Bool := false) : ExportLoadState :=
  loadExportBytesGo bs allowAxioms 0

def gatherExportTaskLps (st : ExportLoadState) (origTaskIdx : Nat) : Array UInt32 :=
  let lOff := (st.taskLpsOff.getD origTaskIdx 0).toNat
  let lLen := (st.taskLpsLen.getD origTaskIdx 0).toNat
  let rec go : Nat → Nat → Array UInt32 → Array UInt32
    | 0, _, acc => acc
    | r + 1, j, acc => go r (j + 1) (acc.push (st.taskLpsPool.getD (lOff + j) 0))
  go lLen 0 (emptyU32 lLen)

/-- Phase-B lazy `.thm`/`.opaq` proof decoder into worker-local `ScratchExprSoA` (`bit 29 = 1`).
Returns `(code, arena', eid)` where `0 = ok`, `1 = fallbackToHExpr`, `2 = decline`, `3 = reject`. -/
def decodeExportTaskProofToScratch3 (st : ExportLoadState) (origTaskIdx : Nat)
    (valExportSlot : UInt32) (a : ConIxArena) (epoch : UInt32) : UInt32 × ConIxArena × ExprId :=
  if valExportSlot == notFound32 then (3, a, nullHandle)
  else
    let lps := gatherExportTaskLps st origTaskIdx
    let im := st.taskInertMask.getD origTaskIdx 0
    let memoCap := roundUpPow2 (st.proofTbl.size + 64) 256 8192
    let memo0 := EpochMap32.empty memoCap 8
    let (code, a1, _, eid) :=
      matExportExprToScratchMemo st.names st.keyToCid st.levels st.proofTbl lps im epoch
        (st.proofTbl.size + 64) valExportSlot.toNat a memo0
    (code, a1, eid)

/-- Compatibility wrapper returning `Bool × ConIxArena × ExprId`. -/
def decodeExportTaskProofToScratch (st : ExportLoadState) (origTaskIdx : Nat)
    (valExportSlot : UInt32) (a : ConIxArena) (epoch : UInt32) : Bool × ConIxArena × ExprId :=
  let (code, a1, eid) := decodeExportTaskProofToScratch3 st origTaskIdx valExportSlot a epoch
  (code == (0 : UInt32), a1, eid)

/-- Phase-B O(DAG)-memoized lazy `.thm`/`.opaq` proof decoder directly to `HExpr .anon`
(zero tree blowup even on depth-60 DAG towers!).
Returns `(status, valH)` where `0 = ok`, `1 = reject`, `2 = decline` (inert const / `byteArrayVal`). -/
def decodeExportTaskValHExpr (st : ExportLoadState) (origTaskIdx : Nat)
    (valExportSlot : UInt32) : UInt32 × HExpr .anon :=
  if valExportSlot == notFound32 then (arenaReject, HExpr.dummy)
  else
    let lps := gatherExportTaskLps st origTaskIdx
    let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
    let im := st.taskInertMask.getD origTaskIdx 0
    let (code, _, valH) :=
      matExportExprToEH st.names st.levels st.proofTbl lps lpNums im valExportSlot.toNat
    (code, valH)

end Ix.ConIx

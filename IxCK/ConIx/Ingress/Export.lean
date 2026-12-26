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
        let bn := b.toNat
        if Nat.blt bn 0x80 then
          parseJsonStrFullLoop bs endPos rem (pos + 1) (acc.push b)
        else if Nat.ble 0xC2 bn && Nat.ble bn 0xDF then
          if !Nat.blt (pos + 1) endPos then (false, acc, pos)
          else
            let b1 := bs.getD (pos + 1) 0
            if Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF then
              parseJsonStrFullLoop bs endPos rem (pos + 2) ((acc.push b).push b1)
            else (false, acc, pos)
        else if Nat.ble 0xE0 bn && Nat.ble bn 0xEF then
          if !Nat.blt (pos + 2) endPos then (false, acc, pos)
          else
            let b1 := bs.getD (pos + 1) 0
            let b2 := bs.getD (pos + 2) 0
            let b1Ok :=
              if Nat.beq bn 0xE0 then Nat.ble 0xA0 b1.toNat && Nat.ble b1.toNat 0xBF
              else if Nat.beq bn 0xED then Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0x9F
              else Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF
            if b1Ok && Nat.ble 0x80 b2.toNat && Nat.ble b2.toNat 0xBF then
              parseJsonStrFullLoop bs endPos rem (pos + 3) (((acc.push b).push b1).push b2)
            else (false, acc, pos)
        else if Nat.ble 0xF0 bn && Nat.ble bn 0xF4 then
          if !Nat.blt (pos + 3) endPos then (false, acc, pos)
          else
            let b1 := bs.getD (pos + 1) 0
            let b2 := bs.getD (pos + 2) 0
            let b3 := bs.getD (pos + 3) 0
            let b1Ok :=
              if Nat.beq bn 0xF0 then Nat.ble 0x90 b1.toNat && Nat.ble b1.toNat 0xBF
              else if Nat.beq bn 0xF4 then Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0x8F
              else Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF
            if b1Ok && Nat.ble 0x80 b2.toNat && Nat.ble b2.toNat 0xBF &&
               Nat.ble 0x80 b3.toNat && Nat.ble b3.toNat 0xBF then
              parseJsonStrFullLoop bs endPos rem (pos + 4) ((((acc.push b).push b1).push b2).push b3)
            else (false, acc, pos)
        else (false, acc, pos)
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
                -- Handle UTF-16 surrogate pairs (`\uD800..\uDBFF` followed by `\uDC00..\uDFFF`)
                if Nat.ble 0xD800 cp && Nat.ble cp 0xDBFF then
                  if Nat.ble (pos + 12) endPos &&
                     bs.getD (pos + 6) 0 == (0x5C : UInt8) &&
                     bs.getD (pos + 7) 0 == (0x75 : UInt8) then
                    let l0 := hexNibble (bs.getD (pos + 8) 0)
                    let l1 := hexNibble (bs.getD (pos + 9) 0)
                    let l2 := hexNibble (bs.getD (pos + 10) 0)
                    let l3 := hexNibble (bs.getD (pos + 11) 0)
                    if l0 == notFound32 || l1 == notFound32 || l2 == notFound32 || l3 == notFound32 then
                      (false, acc, pos)
                    else
                      let lo := (l0.toNat <<< 12) + (l1.toNat <<< 8) + (l2.toNat <<< 4) + l3.toNat
                      if Nat.ble 0xDC00 lo && Nat.ble lo 0xDFFF then
                        let fullCp := 0x10000 + ((cp - 0xD800) <<< 10) + (lo - 0xDC00)
                        parseJsonStrFullLoop bs endPos rem (pos + 12) (pushUtf8Codepoint acc fullCp)
                      else (false, acc, pos)
                  else (false, acc, pos)
                else if Nat.ble 0xDC00 cp && Nat.ble cp 0xDFFF then
                  (false, acc, pos)  -- reject unpaired low surrogate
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
        if matchBytesAt bs #[0x74, 0x72, 0x75, 0x65] endPos p then (true, .jBool true, p + 4)
        else (false, .jNull, p)
      else if b == (0x66 : UInt8) then
        if matchBytesAt bs #[0x66, 0x61, 0x6C, 0x73, 0x65] endPos p then (true, .jBool false, p + 5)
        else (false, .jNull, p)
      else if b == (0x6E : UInt8) then
        if matchBytesAt bs #[0x6E, 0x75, 0x6C, 0x6C] endPos p then (true, .jNull, p + 4)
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

def keyInAllowedLoop (allowed : Array (Array UInt8)) (k : Array UInt8) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if Nat.ble allowed.size i then false
    else if eqBytesArr (allowed.getD i (emptyU8 0)) k then true
    else keyInAllowedLoop allowed k rem (i + 1)

/-- Verify every key in `fields` belongs to `allowed` and no key is duplicated (rejects unknown
keys such as legacy `forallE.pw` in `binder_pw_field.ndjson`!). -/
def jObjKeysAllowedAndNodup (fields : Array (Array UInt8 × JVal))
    (allowed : Array (Array UInt8)) : Bool :=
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
def kByteArrayVal : Array UInt8 := #[0x62,0x79,0x74,0x65,0x41,0x72,0x72,0x61,0x79,0x56,0x61,0x6C] -- "byteArrayVal"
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
def kAll      : Array UInt8 := #[0x61, 0x6C, 0x6C]                                           -- "all"
def kCidx     : Array UInt8 := #[0x63, 0x69, 0x64, 0x78]                                     -- "cidx"
def kNumParams  : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x50, 0x61, 0x72, 0x61, 0x6D, 0x73]     -- "numParams"
def kNumFields  : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x46, 0x69, 0x65, 0x6C, 0x64, 0x73]     -- "numFields"
def kNumIndices : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x49, 0x6E, 0x64, 0x69, 0x63, 0x65, 0x73] -- "numIndices"
def kNumNested  : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x4E, 0x65, 0x73, 0x74, 0x65, 0x64]     -- "numNested"
def kNumMotives : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x4D, 0x6F, 0x74, 0x69, 0x76, 0x65, 0x73] -- "numMotives"
def kNumMinors  : Array UInt8 := #[0x6E, 0x75, 0x6D, 0x4D, 0x69, 0x6E, 0x6F, 0x72, 0x73]     -- "numMinors"
def kInduct   : Array UInt8 := #[0x69, 0x6E, 0x64, 0x75, 0x63, 0x74]                         -- "induct"
def kKind     : Array UInt8 := #[0x6B, 0x69, 0x6E, 0x64]                                     -- "kind"
def kK        : Array UInt8 := #[0x6B]                                                       -- "k"
def kRules    : Array UInt8 := #[0x72, 0x75, 0x6C, 0x65, 0x73]                               -- "rules"
def kCtor     : Array UInt8 := #[0x63, 0x74, 0x6F, 0x72]                                     -- "ctor"
def kNfields  : Array UInt8 := #[0x6E, 0x66, 0x69, 0x65, 0x6C, 0x64, 0x73]                   -- "nfields"
def kRhs      : Array UInt8 := #[0x72, 0x68, 0x73]                                           -- "rhs"
def kLift     : Array UInt8 := #[0x6C, 0x69, 0x66, 0x74]                                     -- "lift"
def kInd      : Array UInt8 := #[0x69, 0x6E, 0x64]                                           -- "ind"
def kBinderInfo : Array UInt8 := #[0x62, 0x69, 0x6E, 0x64, 0x65, 0x72, 0x49, 0x6E, 0x66, 0x6F]
def kIsImpredicative : Array UInt8 := #[0x69,0x73,0x49,0x6D,0x70,0x72,0x65,0x64,0x69,0x63,0x61,0x74,0x69,0x76,0x65]
def kIsK             : Array UInt8 := #[0x69,0x73,0x4B]
def kHasProjections  : Array UInt8 := #[0x68,0x61,0x73,0x50,0x72,0x6F,0x6A,0x65,0x63,0x74,0x69,0x6F,0x6E,0x73]
def kHasEta          : Array UInt8 := #[0x68,0x61,0x73,0x45,0x74,0x61]
def kHasLargeElim    : Array UInt8 := #[0x68,0x61,0x73,0x4C,0x61,0x72,0x67,0x65,0x45,0x6C,0x69,0x6D]
def kIsRec           : Array UInt8 := #[0x69,0x73,0x52,0x65,0x63]
def kIsReflexive     : Array UInt8 := #[0x69,0x73,0x52,0x65,0x66,0x6C,0x65,0x78,0x69,0x76,0x65]
def nmRecUnder       : Array UInt8 := #[0x72,0x65,0x63,0x5F]

-- Canonical Lean role name components (zero `String`, matched purely by `(parent, bytes)`)
def nmNat          : Array UInt8 := #[0x4E, 0x61, 0x74]
def nmZero         : Array UInt8 := #[0x7A, 0x65, 0x72, 0x6F]
def nmSucc         : Array UInt8 := #[0x73, 0x75, 0x63, 0x63]
def nmRec          : Array UInt8 := #[0x72, 0x65, 0x63]
def nmPred         : Array UInt8 := #[0x70, 0x72, 0x65, 0x64]
def nmAdd          : Array UInt8 := #[0x61, 0x64, 0x64]
def nmSub          : Array UInt8 := #[0x73, 0x75, 0x62]
def nmMul          : Array UInt8 := #[0x6D, 0x75, 0x6C]
def nmPow          : Array UInt8 := #[0x70, 0x6F, 0x77]
def nmBeq          : Array UInt8 := #[0x62, 0x65, 0x71]
def nmBle          : Array UInt8 := #[0x62, 0x6C, 0x65]
def nmBool         : Array UInt8 := #[0x42, 0x6F, 0x6F, 0x6C]
def nmFalseCap     : Array UInt8 := #[0x46, 0x61, 0x6C, 0x73, 0x65]
def nmFalseLow     : Array UInt8 := #[0x66, 0x61, 0x6C, 0x73, 0x65]
def nmTrueCap      : Array UInt8 := #[0x54, 0x72, 0x75, 0x65]
def nmTrueLow      : Array UInt8 := #[0x74, 0x72, 0x75, 0x65]
def nmEq           : Array UInt8 := #[0x45, 0x71]
def nmRefl         : Array UInt8 := #[0x72, 0x65, 0x66, 0x6C]
def nmPUnit        : Array UInt8 := #[0x50, 0x55, 0x6E, 0x69, 0x74]
def nmUnit         : Array UInt8 := #[0x75, 0x6E, 0x69, 0x74]
def nmEmpty        : Array UInt8 := #[0x45, 0x6D, 0x70, 0x74, 0x79]
def nmQuot         : Array UInt8 := #[0x51, 0x75, 0x6F, 0x74]
def nmMk           : Array UInt8 := #[0x6D, 0x6B]
def nmLift         : Array UInt8 := #[0x6C, 0x69, 0x66, 0x74]
def nmInd          : Array UInt8 := #[0x69, 0x6E, 0x64]
def nmSound        : Array UInt8 := #[0x73, 0x6F, 0x75, 0x6E, 0x64]
def nmPropext      : Array UInt8 := #[0x70, 0x72, 0x6F, 0x70, 0x65, 0x78, 0x74]
def nmClassical    : Array UInt8 := #[0x43, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x63, 0x61, 0x6C]
def nmChoice       : Array UInt8 := #[0x63, 0x68, 0x6F, 0x69, 0x63, 0x65]
def nmSorryAx      : Array UInt8 := #[0x73, 0x6F, 0x72, 0x72, 0x79, 0x41, 0x78]
def nmString       : Array UInt8 := #[0x53, 0x74, 0x72, 0x69, 0x6E, 0x67]
def nmOfList       : Array UInt8 := #[0x6F, 0x66, 0x4C, 0x69, 0x73, 0x74]
def nmList         : Array UInt8 := #[0x4C, 0x69, 0x73, 0x74]
def nmNil          : Array UInt8 := #[0x6E, 0x69, 0x6C]
def nmCons         : Array UInt8 := #[0x63, 0x6F, 0x6E, 0x73]
def nmChar         : Array UInt8 := #[0x43, 0x68, 0x61, 0x72]
def nmOfNat        : Array UInt8 := #[0x6F, 0x66, 0x4E, 0x61, 0x74]
def nmAnd          : Array UInt8 := #[0x41, 0x6E, 0x64]
def nmIntro        : Array UInt8 := #[0x69, 0x6E, 0x74, 0x72, 0x6F]
def nmIff          : Array UInt8 := #[0x49, 0x66, 0x66]
def nmNonempty     : Array UInt8 := #[0x4E, 0x6F, 0x6E, 0x65, 0x6D, 0x70, 0x74, 0x79]
def nmLean         : Array UInt8 := #[0x4C, 0x65, 0x61, 0x6E]
def nmTrustComp    : Array UInt8 := #[0x74,0x72,0x75,0x73,0x74,0x43,0x6F,0x6D,0x70,0x69,0x6C,0x65,0x72]
def nmReduceBool   : Array UInt8 := #[0x72,0x65,0x64,0x75,0x63,0x65,0x42,0x6F,0x6F,0x6C]
def nmReduceNat    : Array UInt8 := #[0x72,0x65,0x64,0x75,0x63,0x65,0x4E,0x61,0x74]
def nmOfReduceBool : Array UInt8 := #[0x6F,0x66,0x52,0x65,0x64,0x75,0x63,0x65,0x42,0x6F,0x6F,0x6C]
def nmOfReduceNat  : Array UInt8 := #[0x6F,0x66,0x52,0x65,0x64,0x75,0x63,0x65,0x4E,0x61,0x74]

/-! ## Dense + Sparse Export-ID Partial Map (`ExportIdMap`, Fix #4) -/

/-- Partial map from arbitrary external `lean4export` IDs (`in`, `il`, `ie`) to dense
internal table slots (`UInt32`). Contiguous streams hit the O(1) dense array with zero
hashing; gaps and out-of-order IDs (`{"in":99,…}`) spill cleanly into `EnvHashMap64`. -/
structure ExportIdMap where
  dense  : Array UInt32
  sparse : EnvHashMap64
  bigK   : Array Nat
  bigV   : Array UInt32
  deriving Inhabited

namespace ExportIdMap

def empty (cap : Nat := 128) : ExportIdMap :=
  { dense  := envEmptyU32 cap
    sparse := EnvHashMap64.empty 16
    bigK   := envEmptyNat 4 0
    bigV   := envEmptyU32 4 }

/-- Pre-bind external ID `0` to dense slot `0` (for implicit `Name.anonymous` / `Level.zero`). -/
def singletonZero (cap : Nat := 128) : ExportIdMap :=
  { dense  := (envEmptyU32 cap).push 0
    sparse := EnvHashMap64.empty 16
    bigK   := envEmptyNat 4 0
    bigV   := envEmptyU32 4 }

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

@[inline] def getSlot (m : ExportIdMap) (extId : Nat) : UInt32 :=
  if Nat.blt extId m.dense.size then
    let v := m.dense.getD extId notFound32
    if v != notFound32 then v
    else if m.isDenseOnly then notFound32
    else m.lookupSparse extId
  else if m.isDenseOnly then notFound32
  else m.lookupSparse extId

/-- Bind `extId ↦ slot`. Returns `(false, m)` if `extId` is already bound! -/
def insertSlot (m : ExportIdMap) (extId : Nat) (slot : UInt32) : Bool × ExportIdMap :=
  if m.getSlot extId != notFound32 then (false, m)
  else if Nat.beq extId m.dense.size then
    (true, { m with dense := m.dense.push slot })
  else if Nat.blt extId m.dense.size then
    (true, { m with dense := m.dense.setIfInBounds extId slot })
  else if Nat.blt extId 0x7FFFFFFFFFFFFFFE then
    (true, { m with sparse := m.sparse.insert (UInt64.ofNat extId) slot })
  else
    (true, { m with bigK := m.bigK.push extId, bigV := m.bigV.push slot })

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
  dedupHead : EnvHashMap64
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
    dedupHead := EnvHashMap64.empty (natMax 64 cap)
    dedupNext := (envEmptyU32 cap).push notFound32
    idMap     := ExportIdMap.singletonZero cap }

@[inline] def size (t : ExportNameTable) : Nat := t.parent.size

/-- Classify `(preSlot, seg)` into `(pinnedCid, roleOpt, isClass, isLean, inertKind)`. -/
def classifyStrName (t : ExportNameTable) (preIdx : Nat) (seg : Array UInt8) :
    ConstId × Option Role × Bool × Bool × UInt8 :=
  if Nat.beq preIdx 0 then
    if eqBytesArr seg nmNat then (cidNat, some .nat, false, false, 0)
    else if eqBytesArr seg nmBool then (cidBool, some .bool, false, false, 0)
    else if eqBytesArr seg nmEq then (cidEq, some .eq, false, false, 0)
    else if eqBytesArr seg nmPUnit then (cidPUnit, some .punit, false, false, 0)
    else if eqBytesArr seg nmEmpty then (cidEmpty, some .empty, false, false, 0)
    else if eqBytesArr seg nmFalseCap then (cidFalse, some .false, false, false, 0)
    else if eqBytesArr seg nmTrueCap then (notFound32, some .true, false, false, 0)
    else if eqBytesArr seg nmQuot then (cidQuot, some .quot, false, false, 0)
    else if eqBytesArr seg nmPropext then (cidPropext, some .propext, false, false, 0)
    else if eqBytesArr seg nmSorryAx then (cidSorryAxMarker, some .sorryAx, false, false, 0)
    else if eqBytesArr seg nmString then (cidString, some .string, false, false, 0)
    else if eqBytesArr seg nmList then (cidList, some .list, false, false, 0)
    else if eqBytesArr seg nmChar then (cidChar, some .char, false, false, 0)
    else if eqBytesArr seg nmAnd then (cidAnd, some .and, false, false, 0)
    else if eqBytesArr seg nmIff then (notFound32, some .iff, false, false, 0)
    else if eqBytesArr seg nmNonempty then (notFound32, some .nonempty, false, false, 0)
    else if eqBytesArr seg nmClassical then (notFound32, none, true, false, 0)
    else if eqBytesArr seg nmLean then (notFound32, none, false, true, 0)
    else (notFound32, none, false, false, 0)
  else
    let pKey := t.canonKey.getD preIdx (.id Address.zero)
    match pKey with
    | .role .nat =>
      if eqBytesArr seg nmZero then (cidNatZero, some .natZero, false, false, 0)
      else if eqBytesArr seg nmSucc then (cidNatSucc, some .natSucc, false, false, 0)
      else if eqBytesArr seg nmRec then (cidNatRec, some .natRec, false, false, 0)
      else if eqBytesArr seg nmPred then (cidNatPred, some .natPred, false, false, 0)
      else if eqBytesArr seg nmAdd then (cidNatAdd, some .natAdd, false, false, 0)
      else if eqBytesArr seg nmSub then (cidNatSub, some .natSub, false, false, 0)
      else if eqBytesArr seg nmMul then (cidNatMul, some .natMul, false, false, 0)
      else if eqBytesArr seg nmPow then (cidNatPow, some .natPow, false, false, 0)
      else if eqBytesArr seg nmBeq then (cidNatBeq, some .natBeq, false, false, 0)
      else if eqBytesArr seg nmBle then (cidNatBle, some .natBle, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .bool =>
      if eqBytesArr seg nmFalseLow then (cidBoolFalse, some .boolFalse, false, false, 0)
      else if eqBytesArr seg nmTrueLow then (cidBoolTrue, some .boolTrue, false, false, 0)
      else if eqBytesArr seg nmRec then (cidBoolRec, some .boolRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .eq =>
      if eqBytesArr seg nmRefl then (cidEqRefl, some .eqRefl, false, false, 0)
      else if eqBytesArr seg nmRec then (cidEqRec, some .eqRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .punit =>
      if eqBytesArr seg nmUnit then (cidPUnitUnit, some .punitUnit, false, false, 0)
      else if eqBytesArr seg nmRec then (cidPUnitRec, some .punitRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .empty =>
      if eqBytesArr seg nmRec then (cidEmptyRec, some .emptyRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .false =>
      if eqBytesArr seg nmRec then (cidFalseRec, some .falseRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .true =>
      if eqBytesArr seg nmIntro then (notFound32, some .trueIntro, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .quot =>
      if eqBytesArr seg nmMk then (cidQuotMk, some .quotMk, false, false, 0)
      else if eqBytesArr seg nmLift then (cidQuotLift, some .quotLift, false, false, 0)
      else if eqBytesArr seg nmInd then (cidQuotInd, some .quotInd, false, false, 0)
      else if eqBytesArr seg nmSound then (cidQuotSound, some .quotSound, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .string =>
      if eqBytesArr seg nmOfList then (cidStringOfList, some .stringOfList, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .list =>
      if eqBytesArr seg nmNil then (cidListNil, some .listNil, false, false, 0)
      else if eqBytesArr seg nmCons then (cidListCons, some .listCons, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .char =>
      if eqBytesArr seg nmOfNat then (cidCharOfNat, some .charOfNat, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .and =>
      if eqBytesArr seg nmIntro then (cidAndIntro, some .andIntro, false, false, 0)
      else if eqBytesArr seg nmRec then (cidAndRec, some .andRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .iff =>
      if eqBytesArr seg nmIntro then (notFound32, some .iffIntro, false, false, 0)
      else if eqBytesArr seg nmRec then (notFound32, some .iffRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | .role .nonempty =>
      if eqBytesArr seg nmIntro then (notFound32, some .nonemptyIntro, false, false, 0)
      else if eqBytesArr seg nmRec then (notFound32, some .nonemptyRec, false, false, 0)
      else (notFound32, none, false, false, 0)
    | _ =>
      if t.isClassNm.getD preIdx 0 == (1 : UInt8) && eqBytesArr seg nmChoice then
        (cidChoice, some .choice, false, false, 0)
      else if t.isLeanNs.getD preIdx 0 == (1 : UInt8) then
        if eqBytesArr seg nmTrustComp then (notFound32, some .trustCompiler, false, false, 2)
        else if eqBytesArr seg nmReduceBool then (notFound32, some .reduceBool, false, false, 2)
        else if eqBytesArr seg nmReduceNat then (notFound32, some .reduceNat, false, false, 2)
        else if eqBytesArr seg nmOfReduceBool then (notFound32, some .ofReduceBool, false, false, 2)
        else if eqBytesArr seg nmOfReduceNat then (notFound32, some .ofReduceNat, false, false, 2)
        else (notFound32, none, false, false, 0)
      else (notFound32, none, false, false, 0)

def strHash63 (preIdx : Nat) (seg : Array UInt8) : UInt64 :=
  let h32 := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 (UInt32.ofNat preIdx) (0x53545231 : UInt32))
  let k := (mix58 ((UInt64.ofNat preIdx) ||| ((1 : UInt64) <<< (32 : UInt64))) h32.toUInt64) &&& keyMask63
  if k == (0 : UInt64) || k == emptyKey64 then (1 : UInt64) else k

def numHash63 (preIdx nv : Nat) : UInt64 :=
  let k := (mix58 ((UInt64.ofNat preIdx) ||| ((2 : UInt64) <<< (32 : UInt64))) (UInt64.ofNat nv)) &&& keyMask63
  if k == (0 : UInt64) || k == emptyKey64 then (2 : UInt64) else k

def findExistingStrLoop (t : ExportNameTable) (preIdx : UInt32) (seg : Array UInt8) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, cur =>
    if cur == notFound32 then notFound32
    else
      let ci := cur.toNat
      if t.compKind.getD ci 0 == (1 : UInt8) &&
         t.parent.getD ci notFound32 == preIdx &&
         eqSliceBytes t.strBuf (t.strOff.getD ci 0).toNat (t.strLen.getD ci 0).toNat seg then
        cur
      else
        findExistingStrLoop t preIdx seg fuel (t.dedupNext.getD ci notFound32)

def findExistingNumLoop (t : ExportNameTable) (preIdx : UInt32) (nv : Nat) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, cur =>
    if cur == notFound32 then notFound32
    else
      let ci := cur.toNat
      if t.compKind.getD ci 0 == (2 : UInt8) &&
         t.parent.getD ci notFound32 == preIdx &&
         Nat.beq (t.numVal.getD ci 0) nv then
        cur
      else
        findExistingNumLoop t preIdx nv fuel (t.dedupNext.getD ci notFound32)

/-- Append a new string component at `preIdx` (preserved for `Olean.lean` compatibility). -/
def pushStr (t : ExportNameTable) (preIdx : Nat) (seg : Array UInt8) : ExportNameTable :=
  let newSlot := t.parent.size
  let ph := t.hash32.getD preIdx (0x13579BDF : UInt32)
  let h := hashSliceU8Loop seg 0 seg.size seg.size 0 (mixHash32 ph (0x2E : UInt32))
  let ng :=
    if isGeneratedComponent seg 0 seg.size then t.nsGroup.getD preIdx (1 : UInt32)
    else if Nat.beq preIdx 0 then hashToNsGroup23 h
    else hashToNsGroup23 ph
  let (pin, roleOpt, isCls, isLn, inert) := t.classifyStrName preIdx seg
  let key : Key .anon := match roleOpt with
    | some r => .role r
    | none => mkAnonIdKey h newSlot
  let sOff := t.strBuf.size
  let h63 := strHash63 preIdx seg
  let oldHead := t.dedupHead.getRaw h63
  { parent    := t.parent.push (UInt32.ofNat preIdx)
    hash32    := t.hash32.push h
    nsGroup   := t.nsGroup.push ng
    pinnedCid := t.pinnedCid.push pin
    assigned  := t.assigned.push notFound32
    isClassNm := t.isClassNm.push (if isCls then (1 : UInt8) else (0 : UInt8))
    isLeanNs  := t.isLeanNs.push (if isLn then (1 : UInt8) else (0 : UInt8))
    inertKind := t.inertKind.push inert
    canonKey  := t.canonKey.push key
    compKind  := t.compKind.push 1
    strOff    := t.strOff.push (UInt32.ofNat sOff)
    strLen    := t.strLen.push (UInt32.ofNat seg.size)
    strBuf    := appendU8ArrLoop seg seg.size 0 t.strBuf
    numVal    := t.numVal.push 0
    dedupHead := t.dedupHead.insert h63 (UInt32.ofNat newSlot)
    dedupNext := t.dedupNext.push oldHead
    idMap     := t.idMap }

/-- Append a new numeric component at `preIdx` (preserved for `Olean.lean` compatibility). -/
def pushNum (t : ExportNameTable) (preIdx numVal : Nat) : ExportNameTable :=
  let newSlot := t.parent.size
  let ph := t.hash32.getD preIdx (0x13579BDF : UInt32)
  let h := mixHash32 ph (UInt32.ofNat numVal)
  let ng := t.nsGroup.getD preIdx (1 : UInt32)
  let key := mkAnonIdKey h newSlot
  let h63 := numHash63 preIdx numVal
  let oldHead := t.dedupHead.getRaw h63
  { parent    := t.parent.push (UInt32.ofNat preIdx)
    hash32    := t.hash32.push h
    nsGroup   := t.nsGroup.push ng
    pinnedCid := t.pinnedCid.push notFound32
    assigned  := t.assigned.push notFound32
    isClassNm := t.isClassNm.push 0
    isLeanNs  := t.isLeanNs.push 0
    inertKind := t.inertKind.push 0
    canonKey  := t.canonKey.push key
    compKind  := t.compKind.push 2
    strOff    := t.strOff.push 0
    strLen    := t.strLen.push 0
    strBuf    := t.strBuf
    numVal    := t.numVal.push numVal
    dedupHead := t.dedupHead.insert h63 (UInt32.ofNat newSlot)
    dedupNext := t.dedupNext.push oldHead
    idMap     := t.idMap }

/-- Bind external export ID `extId` to `Name.str pre seg` with exact canonical deduplication
and duplicate-rebind rejection (Fix #4 + copy-name soundness!). -/
def bindStr (t : ExportNameTable) (extId preExtId : Nat) (seg : Array UInt8) :
    Bool × ExportNameTable :=
  if t.idMap.getSlot extId != notFound32 then (false, t)
  else
    let preSlot := t.idMap.getSlot preExtId
    if preSlot == notFound32 then (false, t)
    else
      let h63 := strHash63 preSlot.toNat seg
      let hit := findExistingStrLoop t preSlot seg 64 (t.dedupHead.getRaw h63)
      if hit != notFound32 then
        let (okM, im') := t.idMap.insertSlot extId hit
        (okM, { t with idMap := im' })
      else
        let newSlot := UInt32.ofNat t.parent.size
        let t1 := t.pushStr preSlot.toNat seg
        let (okM, im') := t1.idMap.insertSlot extId newSlot
        (okM, { t1 with idMap := im' })

/-- Bind external export ID `extId` to `Name.num pre nv` with exact canonical deduplication
and duplicate-rebind rejection. -/
def bindNum (t : ExportNameTable) (extId preExtId nv : Nat) :
    Bool × ExportNameTable :=
  if t.idMap.getSlot extId != notFound32 then (false, t)
  else
    let preSlot := t.idMap.getSlot preExtId
    if preSlot == notFound32 then (false, t)
    else
      let h63 := numHash63 preSlot.toNat nv
      let hit := findExistingNumLoop t preSlot nv 64 (t.dedupHead.getRaw h63)
      if hit != notFound32 then
        let (okM, im') := t.idMap.insertSlot extId hit
        (okM, { t with idMap := im' })
      else
        let newSlot := UInt32.ofNat t.parent.size
        let t1 := t.pushNum preSlot.toNat nv
        let (okM, im') := t1.idMap.insertSlot extId newSlot
        (okM, { t1 with idMap := im' })

@[inline] def keyOfSlot (t : ExportNameTable) (slot : Nat) : Key .anon :=
  t.canonKey.getD slot (.id Address.zero)

@[inline] def keyOfName (t : ExportNameTable) (nameIdx : Nat) (_cid : ConstId) : Key .anon :=
  t.keyOfSlot nameIdx

/-- Check if canonical name slot `recSlot` is `Name.str parentSlot "rec"`. -/
def isRecOfSlot (t : ExportNameTable) (recSlot parentSlot : UInt32) : Bool :=
  let ri := recSlot.toNat
  t.compKind.getD ri 0 == (1 : UInt8) &&
  t.parent.getD ri notFound32 == parentSlot &&
  eqSliceBytes t.strBuf (t.strOff.getD ri 0).toNat (t.strLen.getD ri 0).toNat nmRec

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
  let slot := UInt32.ofNat t.tag.size
  let (okM, im') := t.idMap.insertSlot extId slot
  if !okM then (false, t)
  else (true, { tag := t.tag.push tg, op0 := t.op0.push a, op1 := t.op1.push b, idMap := im' })

end ExportLevelTable

/-- Compact **`12 B/node`** read-only lazy `ProofExportTable` (`tag`, `op0`, `op1`)
holding every `{"ie":idx,...}` expression record in dense topological order (children already
resolved to dense slots `< self`, mapped from arbitrary external IDs via `idMap`).

Tags: `0=bvar`, `1=sort`, `2=const`, `3=app`, `4=lam`, `5=forallE`, `6=letE`,
`7=proj`, `8=natVal`, `9=strVal`, `10=mdata(alias)`, `11=byteArrayVal(decline)`. -/
structure ProofExportTable where
  tag      : Array UInt32
  op0      : Array UInt32
  op1      : Array UInt32
  extra0   : Array UInt32   -- letE: valSlot; proj: subSlot
  extra1   : Array UInt32   -- letE: bodySlot; proj: structNameSlot
  lvlArgs  : Array UInt32   -- flat list of dense level slots for `const`
  natPool  : Array Nat
  strOff   : Array UInt32
  strLen   : Array UInt32
  strBytes : Array UInt8
  idMap    : ExportIdMap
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
    strBytes := envEmptyU8 64
    idMap    := ExportIdMap.empty cap }

@[inline] def size (t : ProofExportTable) : Nat := t.tag.size

def bindNode (t : ProofExportTable) (extId : Nat) (tg a b : UInt32) : Bool × ProofExportTable :=
  let slot := UInt32.ofNat t.tag.size
  let (okM, im') := t.idMap.insertSlot extId slot
  if !okM then (false, t)
  else (true, { t with tag := t.tag.push tg, op0 := t.op0.push a, op1 := t.op1.push b, idMap := im' })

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
  | .role .sorryAx => 1
  | .role .trustCompiler => 2
  | .role .reduceBool => 4
  | .role .reduceNat => 8
  | .role .ofReduceBool => 16
  | .role .ofReduceNat => 32
  | _ => 0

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
        let tg := pt.tag.getD idx 0
        let a0 := pt.op0.getD idx 0
        let a1 := pt.op1.getD idx 0
        let store := fun (m : EHMemo) (e : Expr .anon) (h : HExpr .anon) =>
          let slot := UInt32.ofNat m.exprs.size
          let m' : EHMemo := ⟨m.map.insert k63 slot, m.exprs.push e, m.hexprs.push h⟩
          (arenaAccept, m', e, h)
        if tg == (0 : UInt32) then
          store memo (.bvar a0.toNat) (HExpr.mkBVar a0.toNat)
        else if tg == (1 : UInt32) then
          let (stU, u) := matExportLvlToKernel lvls lpNames lpNums 128 a0.toNat
          if stU != arenaAccept then (stU, memo, .sort .zero, HExpr.mkSort .zero)
          else store memo (.sort u) (HExpr.mkSort u)
        else if tg == (2 : UInt32) then
          let nmSlot := a0.toNat
          let key := names.keyOfSlot nmSlot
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
            else store memo (.const key us) (HExpr.mkConst key us)
        else if tg == (3 : UInt32) then
          let (st1, m1, ef, hf) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, m2, ea, ha) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a1.toNat m1
            if st2 != arenaAccept then (st2, m2, .sort .zero, HExpr.mkSort .zero)
            else store m2 (.app ef ea) (HExpr.mkApp hf ha)
        else if tg == (4 : UInt32) || tg == (5 : UInt32) then
          let (st1, m1, et, ht) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else
            let (st2, m2, eb, hb) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a1.toNat m1
            if st2 != arenaAccept then (st2, m2, .sort .zero, HExpr.mkSort .zero)
            else if tg == (4 : UInt32) then
              store m2 (.lam et eb { pw := .never }) (HExpr.mkLam ht hb { pw := .never })
            else
              store m2 (.forallE et eb { pw := .never }) (HExpr.mkForallE ht hb { pw := .never })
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
              else store m3 (.letE et ev eb { nonDep := false }) (HExpr.mkLetE ht hv hb { nonDep := false })
        else if tg == (7 : UInt32) then
          let subIdx := (pt.extra0.getD a1.toNat 0).toNat
          let sNameSlot := (pt.extra1.getD a1.toNat 0).toNat
          let sKey := names.keyOfSlot sNameSlot
          if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then
            (arenaDecline, memo, .sort .zero, HExpr.mkSort .zero)
          else
            let (st1, m1, es, hs) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel subIdx memo
            if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
            else store m1 (.proj sKey a0.toNat es) (HExpr.mkProj sKey a0.toNat hs)
        else if tg == (8 : UInt32) then
          let v := pt.natPool.getD a0.toNat 0
          store memo (.lit (.natVal v)) (HExpr.mkLit (.natVal v))
        else if tg == (9 : UInt32) then
          let sOff := (pt.strOff.getD a0.toNat 0).toNat
          let sLen := (pt.strLen.getD a0.toNat 0).toNat
          let s := exportStrSliceToString pt.strBytes sOff sLen
          store memo (.lit (.strVal s)) (HExpr.mkLit (.strVal s))
        else if tg == (10 : UInt32) then
          let (st1, m1, e, h) := matExportExprToEHGo names lvls pt lpNames lpNums inertMask fuel a0.toNat memo
          if st1 != arenaAccept then (st1, m1, .sort .zero, HExpr.mkSort .zero)
          else store m1 e h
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

def exportEnvInternBudget : Nat := 2048

/-- Node-budgeted interning into `ConIxEnv`: terminates in at most `budget` total nodes
(preventing exponential blowup on depth-60 DAG towers!), cleanly flagging overflowed
expressions with `ok = false` so Phase B checks their DAG-shared `HExpr` in `IxCK.Native`! -/
def internKernelHExprToEnvGo (keyToCid : KeyTrie .anon ConstId) :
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
        let (l1, uid) := env.levels.internLevel u
        if isSentinel32 uid then (false, { env with levels := l1 }, nullHandle, dm, b0)
        else
          let (e1, id) := ({ env with levels := l1 }).mkSort uid
          (!isSentinel32 id, e1, id, dm, b0)
      | .const _ _ k us =>
        match keyToCid.find? k with
        | none => (false, env, nullHandle, dm, b0)
        | some cid =>
          let rec gatherUs : List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
            | [], el, acc => (true, el, acc)
            | u :: rest, el, acc =>
              let (el1, uid) := el.internLevel u
              if isSentinel32 uid then (false, el1, acc)
              else gatherUs rest el1 (acc.push uid)
          let (okU, l1, uIds) := gatherUs us env.levels (emptyU32 us.length)
          if !okU then (false, { env with levels := l1 }, nullHandle, dm, b0)
          else
            let dm' := u32Max dm (env.consts.maxDepKeyAt cid)
            let (e1, id) := ({ env with levels := l1 }).mkConst cid uIds
            (!isSentinel32 id, e1, id, dm', b0)
      | .app _ _ f a =>
        let (ok1, e1, fid, dm1, b1) := internKernelHExprToEnvGo keyToCid fuel f env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, aid, dm2, b2) := internKernelHExprToEnvGo keyToCid fuel a e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkApp fid aid
            (!isSentinel32 id, e3, id, dm2, b2)
      | .lam _ _ ty bd bm =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, bid, dm2, b2) := internKernelHExprToEnvGo keyToCid fuel bd e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkLam tid bid (encodePwCode8 bm.pw)
            (!isSentinel32 id, e3, id, dm2, b2)
      | .forallE _ _ ty bd bm =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, bid, dm2, b2) := internKernelHExprToEnvGo keyToCid fuel bd e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (e3, id) := e2.mkForallE tid bid (encodePwCode8 bm.pw)
            (!isSentinel32 id, e3, id, dm2, b2)
      | .letE _ _ ty vl bd _ =>
        let (ok1, e1, tid, dm1, b1) := internKernelHExprToEnvGo keyToCid fuel ty env dm b0
        if !ok1 then (false, e1, nullHandle, dm1, b1)
        else
          let (ok2, e2, vid, dm2, b2) := internKernelHExprToEnvGo keyToCid fuel vl e1 dm1 b1
          if !ok2 then (false, e2, nullHandle, dm2, b2)
          else
            let (ok3, e3, bid, dm3, b3) := internKernelHExprToEnvGo keyToCid fuel bd e2 dm2 b2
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
          let (ok1, e1, sid, dm1, b1) := internKernelHExprToEnvGo keyToCid fuel sub env dm b0
          if !ok1 then (false, e1, nullHandle, dm1, b1)
          else
            let (e2, id) := e1.mkProj scid (UInt32.ofNat i) sid
            (!isSentinel32 id, e2, id, u32Max dm1 (e1.consts.maxDepKeyAt scid), b1)

@[inline] def internKernelHExprToEnv (keyToCid : KeyTrie .anon ConstId)
    (fuel : Nat) (e : HExpr .anon) (env : ConIxEnv) (dm : UInt32) :
    Bool × ConIxEnv × ExprId × UInt32 :=
  let (ok, e1, id, dm1, _) :=
    internKernelHExprToEnvGo keyToCid (natMin fuel exportEnvInternBudget) e env dm exportEnvInternBudget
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
        let tg := pt.tag.getD idx 0
        let a0 := pt.op0.getD idx 0
        let a1 := pt.op1.getD idx 0
        let finish := fun (a' : ConIxArena) (m' : EpochMap32) (id : ExprId) =>
          if isSentinel32 id then (1, a', m', nullHandle)
          else (0, a', m'.insert (UInt32.ofNat (idx + 1)) id 0 0 epoch, id)
        if tg == (0 : UInt32) then
          let (a1', id) := a.mkBVar a0 epoch
          finish a1' memo id
        else if tg == (1 : UInt32) then
          let (stU, a1', u) := matExportLvlToScratch lvls lps epoch 64 a0.toNat a
          if stU != (0 : UInt32) then (stU, a1', memo, nullHandle)
          else
            let (a2, id) := a1'.mkSort u epoch
            finish a2 memo id
        else if tg == (2 : UInt32) then
          let nmSlot := a0.toNat
          let key := names.keyOfSlot nmSlot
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
                finish a2 memo id
        else if tg == (3 : UInt32) then
          let (st1, a1', m1, fid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
          if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
          else
            let (st2, a2, m2, aid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a1.toNat a1' m1
            if st2 != (0 : UInt32) then (st2, a2, m2, nullHandle)
            else
              let (a3, id) := a2.mkApp fid aid epoch
              finish a3 m2 id
        else if tg == (4 : UInt32) || tg == (5 : UInt32) then
          let (st1, a1', m1, tid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
          if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
          else
            let (st2, a2, m2, bid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a1.toNat a1' m1
            if st2 != (0 : UInt32) then (st2, a2, m2, nullHandle)
            else
              let (a3, id) :=
                if tg == (4 : UInt32) then a2.mkLam tid bid (inferScratchLamPwCode a2 tid bid) epoch
                else a2.mkForallE tid bid (inferScratchBinderPwCode a2 tid bid) epoch
              finish a3 m2 id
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
                finish a4 m3 id
        else if tg == (7 : UInt32) then
          let subIdx := (pt.extra0.getD a1.toNat 0).toNat
          let sNameSlot := (pt.extra1.getD a1.toNat 0).toNat
          let sKey := names.keyOfSlot sNameSlot
          if (inertMask &&& inertBitOfKey sKey) != (0 : UInt32) then (2, a, memo, nullHandle)
          else
            match keyToCid.find? sKey with
            | none => (1, a, memo, nullHandle)
            | some scid =>
              let (st1, a1', m1, sid) := matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel subIdx a memo
              if st1 != (0 : UInt32) then (st1, a1', m1, nullHandle)
              else
                let (a2, id) := a1'.mkProj scid a0 sid epoch
                finish a2 m1 id
        else if tg == (8 : UInt32) then
          let v := pt.natPool.getD a0.toNat 0
          let (a1', id) := a.mkNatLit v epoch
          finish a1' memo id
        else if tg == (9 : UInt32) then
          let sOff := (pt.strOff.getD a0.toNat 0).toNat
          let sLen := (pt.strLen.getD a0.toNat 0).toNat
          let (a1', id) := a.mkStrLit (bsSliceU8 pt.strBytes sOff sLen) epoch
          finish a1' memo id
        else if tg == (10 : UInt32) then
          matExportExprToScratchMemo names keyToCid lvls pt lps inertMask epoch fuel a0.toNat a memo
        else if tg == (11 : UInt32) then (2, a, memo, nullHandle)
        else (3, a, memo, nullHandle)

/-! ## NDJSON Ingestion State (Synchronized `ConIxEnv` + Verified `IxCK.Native` Phase A!) -/

structure ExportLoadState where
  status        : UInt32 := arenaAccept  -- `0 = OK`, `1 = REJECT`, `2 = DECLINE`
  hasMeta       : Bool   := false
  allowAxioms   : Bool   := false
  phaseADeclined : Bool  := false        -- semantic decline occurred; remaining lines still syntax-checked!
  inertDeclMask : UInt32 := 0            -- bitmask of declared inert constants (`sorryAx`, etc.)
  nextUserCid   : UInt32 := cidFirstUser
  declSeq       : UInt32 := 0
  curCaps       : UInt32 := 0
  natOpCount    : UInt32 := 0
  natOpBits     : UInt32 := 0
  names         : ExportNameTable  := ExportNameTable.empty 256
  levels        : ExportLevelTable := ExportLevelTable.empty 128
  proofTbl      : ProofExportTable := ProofExportTable.empty 256
  env           : ConIxEnv         := ConIxEnv.empty 128 256
  -- Verified `IxCK.Kernel.Checker.Native` Phase-A state (exact slot lockstep: `declSeq == nativeLimit`)
  nativeCtx     : FinalHEnv .anon  := FinalHEnv.empty 256 true
  nativeLimit   : Nat              := 0
  nativeTrie    : FinalTrie .anon  := KeyTrie.empty
  nativeCache   : CheckCache .anon := CheckCache.empty 256 512 512 128
  nativeLC      : LiftCache .anon  := LiftCache.empty 256
  nativeUC      : UnliftCache .anon := UnliftCache.empty 256
  keyToCid      : KeyTrie .anon ConstId := KeyTrie.empty
  taskNs        : Array UInt32     := emptyU32 64
  taskLpsOff    : Array UInt32     := emptyU32 64
  taskLpsLen    : Array UInt32     := emptyU32 64
  taskLpsPool   : Array UInt32     := emptyU32 64
  taskInertMask : Array UInt32     := emptyU32 64
  taskTyH       : Array (HExpr .anon) := #[]
  taskValH      : Array (HExpr .anon) := #[]
  perm          : Array UInt32     := emptyU32 0
  deriving Inhabited

/-- Built-in `.defeq` evidence for the 7 structural `Nat` operations (`Nat.pred..Nat.ble`).
`IxCK.Kernel.Checker.Native` actually checks each recurrence via `certifyNatEqsCached`! -/
def mkDefeqEvidenceList : Nat → List (Evidence (Key .anon × Expr .anon))
  | 0 => []
  | n + 1 => .defeq :: mkDefeqEvidenceList n

def structuralNatEvidences : Evidences .anon :=
  [ (.natPred, mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natPred)).length),
    (.natAdd,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natAdd)).length),
    (.natSub,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natSub)).length),
    (.natMul,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natMul)).length),
    (.natPow,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natPow)).length),
    (.natBeq,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natBeq)).length),
    (.natBle,  mkDefeqEvidenceList (natOpEquationsFO (md := .anon) 0 (.role .natBle)).length) ]

/-- Recompute monotone `curCaps` strictly from verified `nativeCtx` at `nativeLimit`
(anti-spoofing `F-016`: `capBitNat`/`capBitStr` ONLY flip on after structural certification!). -/
def refreshExportCaps (st : ExportLoadState) : ExportLoadState :=
  let hasNat   := st.nativeCtx.hasNat
  let hasStr   := st.nativeCtx.hasStr
  let hasPUnit := st.nativeCtx.hasPUnit
  let hasEq    := hOptIsEqA (st.nativeCtx.indexedFind? st.nativeLimit eqName)
  let hasQuot  := (st.nativeCtx.indexedFind? st.nativeLimit quotName).isSome
  let hasAnd   := (st.nativeCtx.indexedFind? st.nativeLimit (projTableName andName)).isSome
  let caps := packCapsSnap hasNat hasStr hasPUnit hasEq hasQuot hasAnd st.natOpCount st.natOpBits
  { st with curCaps := caps }

/-- Allocate (or retrieve) a `ConstId` for `key`, pinning roles `0..49` to their exact slots. -/
def ensureCidForKey (st : ExportLoadState) (key : Key .anon) : ExportLoadState × ConstId :=
  match st.keyToCid.find? key with
  | some cid => (st, cid)
  | none =>
    let cidOpt : Option ConstId := match key with
      | .role r => roleToCid? r
      | _ => none
    match cidOpt with
    | some pin =>
      if cmetaKind (st.env.consts.meta0At pin) == ckindEmpty then
        ({ st with keyToCid := st.keyToCid.insert key pin }, pin)
      else
        let cid := st.nextUserCid
        ({ st with keyToCid := st.keyToCid.insert key cid, nextUserCid := cid + (1 : UInt32) }, cid)
    | none =>
      let cid := st.nextUserCid
      ({ st with keyToCid := st.keyToCid.insert key cid, nextUserCid := cid + (1 : UInt32) }, cid)

/-- Mirror one verified `ConstantInfo .anon` (already installed in `nativeCtx` at slot `slot`)
into `ConIxEnv` (`ConstSoA`, `RecRuleSoA`, `ProjTableSoA`, `IndCaps`) at `declLimit = slot - 1`! -/
def mirrorNativeConstToConIxEnv (st : ExportLoadState) (ci : ConstantInfo .anon)
    (declLim : UInt32) (ng : UInt32) : ExportLoadState :=
  match ci with
  | .projInfo tbl =>
    match st.keyToCid.find? tbl.structName, st.keyToCid.find? tbl.ctor with
    | some sCid, some cCid =>
      let (l1, sSortId) := st.env.levels.internLevel tbl.structSort
      let env0 := { st.env with levels := l1 }
      let rec intBodies : Nat → Nat → ConIxEnv → Array ExprId → Bool × ConIxEnv × Array ExprId
        | 0, _, env, acc => (true, env, acc)
        | r + 1, i, env, acc =>
          if Nat.ble tbl.bodies.size i then (true, env, acc)
          else
            let bH := HExpr.ofExpr (tbl.bodies.getD i (.sort .zero))
            let (okB, env1, bid, _) := internKernelHExprToEnv st.keyToCid 8192 bH env 0
            if !okB then (false, env1, acc)
            else intBodies r (i + 1) env1 (acc.push bid)
      let (okB, env1, bodyIds) := intBodies tbl.bodies.size 0 env0 (emptyU32 tbl.bodies.size)
      if !okB then st
      else
        let rec intGuards : List Level → EnvLevelSoA → Array LevelId → Bool × EnvLevelSoA × Array LevelId
          | [], el, acc => (true, el, acc)
          | g :: gs, el, acc =>
            let (el1, gid) := el.internLevel g
            if isSentinel32 gid then (false, el1, acc)
            else intGuards gs el1 (acc.push gid)
        let (okG, l2, guardIds) := intGuards tbl.guards env1.levels (emptyU32 tbl.guards.length)
        if !okG then st
        else
          let env2 := { env1 with levels := l2 }
          let (pt', ptIdx) := env2.projTbls.pushTable sCid cCid
            (UInt32.ofNat tbl.levelParams.length) (UInt32.ofNat tbl.numParams)
            sSortId bodyIds guardIds
          let cs := env2.consts
          let cs' := { cs with aux1 := cs.aux1.setIfInBounds sCid.toNat ptIdx }
          { st with env := { env2 with projTbls := pt', consts := cs' } }
    | _, _ => st
  | _ =>
    let cv := ci.toConstantVal
    let (st1, cid) := ensureCidForKey st cv.name
    let hciOpt := st1.nativeCtx.indexedFind? st1.nativeLimit cv.name
    let tyH := match hciOpt with
      | some hci => hci.toConstantVal.type
      | none => HExpr.ofExpr cv.type
    let (okT, env1, tyId, dm1) := internKernelHExprToEnv st1.keyToCid 16384 tyH st1.env 0
    let safeTyId := if okT then tyId else nullHandle
    let nLvls := UInt32.ofNat cv.levelParams.length
    let myKey := computeSchedKey declLim ng dm1
    match ci with
    | .indInfo _ caps =>
      let cBits : UInt32 :=
        (if caps.eta then indCapEta else 0) |||
        (if caps.unitlike then indCapUnitLike else 0) |||
        (if caps.ruleK then indCapRuleK else 0)
      let env2 := installConstWithMasks env1 cid cv.name ckindInd hintOpaque false
        nLvls safeTyId nullHandle cBits 0 declLim myKey st1.curCaps
      { st1 with env := env2 }
    | .ctorInfo _ nP nF =>
      let indCid := match hciOpt with
        | some (.ctorInfo _ _ _ (some ik) _) => (st1.keyToCid.find? ik).getD 0
        | _ => 0
      let a0 := packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)
      let env2 := installConstWithMasks env1 cid cv.name ckindCtor hintOpaque false
        nLvls safeTyId nullHandle a0 indCid declLim myKey st1.curCaps
      { st1 with env := env2 }
    | .recInfo _ mI rP _ =>
      let hRules : List (HRecRule .anon) := match hciOpt with
        | some (.recInfo _ _ _ rs _) => rs
        | _ => []
      let rStart := UInt32.ofNat env1.recRules.size
      let rec pushRules : List (HRecRule .anon) → ConIxEnv → UInt32 → Bool × ConIxEnv × UInt32
        | [], env, cnt => (true, env, cnt)
        | rl :: rest, env, cnt =>
          match st1.keyToCid.find? rl.ctor with
          | none => (false, env, cnt)
          | some cCid =>
            let (okR, env', rhsId, _) := internKernelHExprToEnv st1.keyToCid 16384 rl.rhs env 0
            if !okR then (false, env', cnt)
            else
              let fl : UInt32 :=
                (match rl.fire with | .inert => rflagInert | _ => rflagPlain) |||
                (if rl.k then rflagIsK else 0) |||
                (if rl.eta then rflagIsEta else 0) |||
                (if rl.paramsBlind then rflagParamsBlind else 0)
              let (rr', _) := env'.recRules.pushRule cCid (UInt32.ofNat rl.ctorParams)
                (UInt32.ofNat rl.nfields) rhsId fl
              pushRules rest { env' with recRules := rr' } (cnt + (1 : UInt32))
      let (okRs, env2, rCnt) := pushRules hRules env1 0
      let a0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)
      let a1 := if okRs then packRecRulesSlice rStart rCnt else 0
      let env3 := installConstWithMasks env2 cid cv.name ckindRec hintOpaque false
        nLvls safeTyId nullHandle a0 a1 declLim myKey st1.curCaps
      { st1 with env := env3 }
    | .axiomInfo _ =>
      let env2 := installConstWithMasks env1 cid cv.name ckindAxiom hintOpaque false
        nLvls safeTyId nullHandle 0 0 declLim myKey st1.curCaps
      { st1 with env := env2 }
    | .defnInfo _ val hint =>
      let valH := match hciOpt with
        | some (.defnInfo _ vh _) => vh
        | _ => HExpr.ofExpr val
      let (okV, env2, valId, dm2) := internKernelHExprToEnv st1.keyToCid 16384 valH env1 dm1
      let safeValId := if okV then valId else nullHandle
      let (hKind, hHeight) := match hint with
        | .abbrev => (hintAbbrev, (0 : UInt32))
        | .regular h => (hintRegular, UInt32.ofNat h)
        | .opaque => (hintOpaque, (0 : UInt32))
      let env3 := installConstWithMasks env2 cid cv.name ckindDefn hKind okV
        nLvls safeTyId safeValId hHeight 0 declLim (computeSchedKey declLim ng dm2) st1.curCaps
      { st1 with env := env3 }
    | .thmInfo _ _ =>
      let env2 := installConstWithMasks env1 cid cv.name ckindThm hintOpaque false
        nLvls safeTyId nullHandle 0 0 declLim myKey st1.curCaps
      { st1 with env := env2 }
    | .projInfo _ => st1

/-- Mirror a chronological list of verified constants into `ConIxEnv` starting at `startLim`,
incrementing `declSeq` in exact 1-to-1 lockstep with `nativeLimit`! -/
def mirrorNativeConstList (st : ExportLoadState) (cis : List (ConstantInfo .anon))
    (startLim : UInt32) (ng : UInt32) : ExportLoadState :=
  -- Pre-register every non-proj `Key` in `keyToCid` so constructors/recursors resolve their
  -- sibling formers and constructors even across forward references inside a mutual block!
  let rec preReg : List (ConstantInfo .anon) → ExportLoadState → ExportLoadState
    | [], s => s
    | .projInfo _ :: rest, s => preReg rest s
    | c :: rest, s =>
      let (s1, _) := ensureCidForKey s c.name
      preReg rest s1
  let st0 := preReg cis st
  let rec go : List (ConstantInfo .anon) → UInt32 → ExportLoadState → ExportLoadState
    | [], lim, s => refreshExportCaps { s with declSeq := lim }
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
      match elems.getD i .jNull with
      | .jNat extNm =>
        let sl := names.idMap.getSlot extNm
        if sl == notFound32 then (false, acc)
        else extractNameSlotArrLoop names elems rem (i + 1) (acc.push sl)
      | _ => (false, acc)

def extractLevelSlotArrLoop (lvls : ExportLevelTable) (elems : Array JVal) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, acc => (true, acc)
  | rem + 1, i, acc =>
    if Nat.ble elems.size i then (true, acc)
    else
      match elems.getD i .jNull with
      | .jNat extLv =>
        let sl := lvls.idMap.getSlot extLv
        if sl == notFound32 then (false, acc)
        else extractLevelSlotArrLoop lvls elems rem (i + 1) (acc.push sl)
      | _ => (false, acc)

/-- Fast-path byte-template matcher for canonical dense `{"in":N,"str":{"pre":P,"str":"..."}}`
and `{"in":N,"num":{"pre":P,"i":M}}`. Falls through (`none`) on gaps or non-canonical JSON. -/
def tryFastNameLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  if !st.names.idMap.isDenseOnly then none
  else if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x6E, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.names.idMap.dense.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A, 0x7B, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A] e p1 then
      let (okPre, pre, p2) := parseJsonNat bs e (p1 + 14) 16
      if !okPre || !Nat.blt pre st.names.idMap.dense.size then none
      else if !matchBytesAt bs #[0x2C, 0x22, 0x73, 0x74, 0x72, 0x22, 0x3A] e p2 then none
      else
        let (okS, so, sl, p3) := parseSimpleJsonStr bs e (p2 + 7)
        if !okS || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else
          let (okB, nms') := st.names.bindStr idx pre (bsSliceU8 bs so sl)
          if !okB then some { st with status := arenaReject }
          else some { st with names := nms' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6E, 0x75, 0x6D, 0x22, 0x3A, 0x7B, 0x22, 0x70, 0x72, 0x65, 0x22, 0x3A] e p1 then
      let (okPre, pre, p2) := parseJsonNat bs e (p1 + 14) 16
      if !okPre || !Nat.blt pre st.names.idMap.dense.size then none
      else if !matchBytesAt bs #[0x2C, 0x22, 0x69, 0x22, 0x3A] e p2 then none
      else
        let (okN, nv, p3) := parseJsonNat bs e (p2 + 5) 20
        if !okN || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else
          let (okB, nms') := st.names.bindNum idx pre nv
          if !okB then some { st with status := arenaReject }
          else some { st with names := nms' }
    else none

/-- Fast-path byte-template matcher for canonical dense `{"il":N,"succ":A}` / `max` / `imax` / `param`. -/
def tryFastLevelLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  if !st.levels.idMap.isDenseOnly || !st.names.idMap.isDenseOnly then none
  else if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x6C, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.levels.idMap.dense.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x75, 0x63, 0x63, 0x22, 0x3A] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 8) 16
      let aSl := st.levels.idMap.getSlot a
      if !okA || aSl == notFound32 || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let (okB, ls') := st.levels.bindLevel idx 1 aSl 0
        if !okB then some { st with status := arenaReject } else some { st with levels := ls' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x70, 0x61, 0x72, 0x61, 0x6D, 0x22, 0x3A] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 9) 16
      let aSl := st.names.idMap.getSlot a
      if !okA || aSl == notFound32 || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let (okB, ls') := st.levels.bindLevel idx 4 aSl 0
        if !okB then some { st with status := arenaReject } else some { st with levels := ls' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6D, 0x61, 0x78, 0x22, 0x3A, 0x5B] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 8) 16
      let aSl := st.levels.idMap.getSlot a
      if !okA || aSl == notFound32 || bs.getD p2 0 != (0x2C : UInt8) then none
      else
        let (okB, b, p3) := parseJsonNat bs e (p2 + 1) 16
        let bSl := st.levels.idMap.getSlot b
        if !okB || bSl == notFound32 || !matchBytesAt bs #[0x5D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else
          let (okI, ls') := st.levels.bindLevel idx 2 aSl bSl
          if !okI then some { st with status := arenaReject } else some { st with levels := ls' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x69, 0x6D, 0x61, 0x78, 0x22, 0x3A, 0x5B] e p1 then
      let (okA, a, p2) := parseJsonNat bs e (p1 + 9) 16
      let aSl := st.levels.idMap.getSlot a
      if !okA || aSl == notFound32 || bs.getD p2 0 != (0x2C : UInt8) then none
      else
        let (okB, b, p3) := parseJsonNat bs e (p2 + 1) 16
        let bSl := st.levels.idMap.getSlot b
        if !okB || bSl == notFound32 || !matchBytesAt bs #[0x5D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else
          let (okI, ls') := st.levels.bindLevel idx 3 aSl bSl
          if !okI then some { st with status := arenaReject } else some { st with levels := ls' }
    else none

/-- Fast-path byte-template matcher for canonical dense `{"ie":N,"bvar":K}` / `"sort":U` / `"app":...` / `"natVal":...`. -/
def tryFastExprLine (st : ExportLoadState) (bs : Array UInt8) (s e : Nat) :
    Option ExportLoadState :=
  if !st.proofTbl.idMap.isDenseOnly || !st.levels.idMap.isDenseOnly then none
  else if !matchBytesAt bs #[0x7B, 0x22, 0x69, 0x65, 0x22, 0x3A] e s then none
  else
    let (okIdx, idx, p1) := parseJsonNat bs e (s + 6) 16
    if !okIdx || !Nat.beq idx st.proofTbl.idMap.dense.size then none
    else if matchBytesAt bs #[0x2C, 0x22, 0x62, 0x76, 0x61, 0x72, 0x22, 0x3A] e p1 then
      let (okB, bv, p2) := parseJsonNat bs e (p1 + 8) 16
      if !okB || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let (okI, pt') := st.proofTbl.bindNode idx 0 (UInt32.ofNat bv) 0
        if !okI then some { st with status := arenaReject } else some { st with proofTbl := pt' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x73, 0x6F, 0x72, 0x74, 0x22, 0x3A] e p1 then
      let (okU, u, p2) := parseJsonNat bs e (p1 + 8) 16
      let uSl := st.levels.idMap.getSlot u
      if !okU || uSl == notFound32 || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let (okI, pt') := st.proofTbl.bindNode idx 1 uSl 0
        if !okI then some { st with status := arenaReject } else some { st with proofTbl := pt' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x61, 0x70, 0x70, 0x22, 0x3A, 0x7B, 0x22, 0x66, 0x6E, 0x22, 0x3A] e p1 then
      let (okF, f, p2) := parseJsonNat bs e (p1 + 13) 16
      let fSl := st.proofTbl.idMap.getSlot f
      if !okF || fSl == notFound32 || !matchBytesAt bs #[0x2C, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A] e p2 then none
      else
        let (okA, a, p3) := parseJsonNat bs e (p2 + 7) 16
        let aSl := st.proofTbl.idMap.getSlot a
        if !okA || aSl == notFound32 || !matchBytesAt bs #[0x7D, 0x7D] e p3 || !Nat.beq (p3 + 2) e then none
        else
          let (okI, pt') := st.proofTbl.bindNode idx 3 fSl aSl
          if !okI then some { st with status := arenaReject } else some { st with proofTbl := pt' }
    else if matchBytesAt bs #[0x2C, 0x22, 0x6E, 0x61, 0x74, 0x56, 0x61, 0x6C, 0x22, 0x3A] e p1 then
      let (okN, v, p2) := parseQuotedBigNat bs e (p1 + 10)
      if !okN || !matchBytesAt bs #[0x7D] e p2 || !Nat.beq (p2 + 1) e then none
      else
        let pIdx := st.proofTbl.natPool.size
        let pt1 := { st.proofTbl with natPool := st.proofTbl.natPool.push v }
        let (okI, pt2) := pt1.bindNode idx 8 (UInt32.ofNat pIdx) 0
        if !okI then some { st with status := arenaReject } else some { st with proofTbl := pt2 }
    else none

/-! ## JSON Object Record Handlers (`meta`, `in`, `il`, `ie`) -/

/-- Fix #3: Accept any non-empty `exporter.name` (e.g. `"lean4export"`, `"con-leche-prelude"`,
`"hand-crafted"`), gating strictly on `format.version ∈ {"3.1.0", "3.2.0"}` when `format`
is present (`arenaDecline = 2` on unsupported format version!). -/
def processExportMeta (st : ExportLoadState) (body : JVal) : ExportLoadState :=
  match body with
  | .jObj fs =>
    let expOk : Bool :=
      match jObjGet? fs kExporter with
      | some (.jObj ef) =>
        match jObjGet? ef kName with
        | some (.jStr expName) => Nat.blt 0 expName.size
        | none => true
        | _ => false
      | some (.jStr expName) => Nat.blt 0 expName.size
      | none => true
      | _ => false
    if !expOk then { st with status := arenaReject }
    else
      match jObjGet? fs kFormat with
      | none => { st with hasMeta := true }
      | some (.jObj ff) =>
        match jObjGet? ff kVersion with
        | some (.jStr fmtVer) =>
          if eqBytesArr fmtVer kVer310 || eqBytesArr fmtVer kVer320 then
            { st with hasMeta := true }
          else
            { st with status := arenaDecline }
        | _ => { st with status := arenaReject }
      | _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

def processExportNameObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !jObjKeysAllowedAndNodup fs #[kIn, kStr, kNum] then { st with status := arenaReject }
  else
  match jObjGet? fs kIn with
  | some (.jNat extId) =>
    match jObjGet? fs kStr, jObjGet? fs kNum with
    | some (.jObj sf), none =>
      if !jObjKeysAllowedAndNodup sf #[kPre, kStr] then { st with status := arenaReject }
      else match jObjGet? sf kPre, jObjGet? sf kStr with
      | some (.jNat preExt), some (.jStr seg) =>
        let (ok, nms') := st.names.bindStr extId preExt seg
        if ok then { st with names := nms' } else { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
    | none, some (.jObj nf) =>
      if !jObjKeysAllowedAndNodup nf #[kPre, kI] then { st with status := arenaReject }
      else match jObjGet? nf kPre, jObjGet? nf kI with
      | some (.jNat preExt), some (.jNat nv) =>
        let (ok, nms') := st.names.bindNum extId preExt nv
        if ok then { st with names := nms' } else { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
    | _, _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

def processExportLevelObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !jObjKeysAllowedAndNodup fs #[kIl, kSucc, kMax, kIMax, kParam] then { st with status := arenaReject }
  else
  match jObjGet? fs kIl with
  | some (.jNat extId) =>
    match jObjGet? fs kSucc, jObjGet? fs kMax, jObjGet? fs kIMax, jObjGet? fs kParam with
    | some (.jNat a), none, none, none =>
      let aSl := st.levels.idMap.getSlot a
      if aSl == notFound32 then { st with status := arenaReject }
      else
        let (ok, ls') := st.levels.bindLevel extId 1 aSl 0
        if ok then { st with levels := ls' } else { st with status := arenaReject }
    | none, some (.jArr arr), none, none =>
      if !Nat.beq arr.size 2 then { st with status := arenaReject }
      else match arr.getD 0 .jNull, arr.getD 1 .jNull with
        | .jNat a, .jNat b =>
          let aSl := st.levels.idMap.getSlot a
          let bSl := st.levels.idMap.getSlot b
          if aSl == notFound32 || bSl == notFound32 then { st with status := arenaReject }
          else
            let (ok, ls') := st.levels.bindLevel extId 2 aSl bSl
            if ok then { st with levels := ls' } else { st with status := arenaReject }
        | _, _ => { st with status := arenaReject }
    | none, none, some (.jArr arr), none =>
      if !Nat.beq arr.size 2 then { st with status := arenaReject }
      else match arr.getD 0 .jNull, arr.getD 1 .jNull with
        | .jNat a, .jNat b =>
          let aSl := st.levels.idMap.getSlot a
          let bSl := st.levels.idMap.getSlot b
          if aSl == notFound32 || bSl == notFound32 then { st with status := arenaReject }
          else
            let (ok, ls') := st.levels.bindLevel extId 3 aSl bSl
            if ok then { st with levels := ls' } else { st with status := arenaReject }
        | _, _ => { st with status := arenaReject }
    | none, none, none, some (.jNat nm) =>
      let nmSl := st.names.idMap.getSlot nm
      if nmSl == notFound32 then { st with status := arenaReject }
      else
        let (ok, ls') := st.levels.bindLevel extId 4 nmSl 0
        if ok then { st with levels := ls' } else { st with status := arenaReject }
    | _, _, _, _ => { st with status := arenaReject }
  | _ => { st with status := arenaReject }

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

def processExportExprObj (st : ExportLoadState) (fs : Array (Array UInt8 × JVal)) :
    ExportLoadState :=
  if !Nat.beq fs.size 2 then { st with status := arenaReject }
  else
  match jObjGet? fs kIe with
  | some (.jNat extId) =>
    if st.proofTbl.idMap.getSlot extId != notFound32 then { st with status := arenaReject }
    else if let some (.jNat bv) := jObjGet? fs kBVar then
      let (ok, pt') := st.proofTbl.bindNode extId 0 (UInt32.ofNat bv) 0
      if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
    else if let some (.jNat u) := jObjGet? fs kSort then
      let uSl := st.levels.idMap.getSlot u
      if uSl == notFound32 then { st with status := arenaReject }
      else
        let (ok, pt') := st.proofTbl.bindNode extId 1 uSl 0
        if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
    else if let some (.jObj cf) := jObjGet? fs kConst then
      if !jObjKeysAllowedAndNodup cf #[kName, kUs] then { st with status := arenaReject }
      else match jObjGet? cf kName, jObjGet? cf kUs with
      | some (.jNat nm), some (.jArr usArr) =>
        let nmSl := st.names.idMap.getSlot nm
        if nmSl == notFound32 then { st with status := arenaReject }
        else
          let (okU, us) := extractLevelSlotArrLoop st.levels usArr usArr.size 0 (emptyU32 usArr.size)
          if !okU then { st with status := arenaReject }
          else
            let lSt := st.proofTbl.lvlArgs.size
            let sl := packLvlSlice lSt us.size
            if isSentinel32 sl then { st with status := arenaDecline }
            else
              let pt1 := { st.proofTbl with lvlArgs := appendU32SliceLoop us us.size 0 st.proofTbl.lvlArgs }
              let (ok, pt2) := pt1.bindNode extId 2 nmSl sl
              if ok then { st with proofTbl := pt2 } else { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
    else if let some (.jObj af) := jObjGet? fs kApp then
      if !jObjKeysAllowedAndNodup af #[kFn, kArg] then { st with status := arenaReject }
      else match jObjGet? af kFn, jObjGet? af kArg with
      | some (.jNat f), some (.jNat a) =>
        let fSl := st.proofTbl.idMap.getSlot f
        let aSl := st.proofTbl.idMap.getSlot a
        if fSl == notFound32 || aSl == notFound32 then { st with status := arenaReject }
        else
          let (ok, pt') := st.proofTbl.bindNode extId 3 fSl aSl
          if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
      | _, _ => { st with status := arenaReject }
    else if let some (.jObj lf) := jObjGet? fs kLam then
      if !jObjKeysAllowedAndNodup lf #[kName, kType, kBody, kBinderInfo] then { st with status := arenaReject }
      else match jObjGet? lf kName, jObjGet? lf kType, jObjGet? lf kBody, jObjGet? lf kBinderInfo with
      | some (.jNat bnm), some (.jNat ty), some (.jNat bd), some (.jStr _) =>
        let nmSl := st.names.idMap.getSlot bnm
        let tySl := st.proofTbl.idMap.getSlot ty
        let bdSl := st.proofTbl.idMap.getSlot bd
        if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then
          { st with status := arenaReject }
        else
          let (ok, pt') := st.proofTbl.bindNode extId 4 tySl bdSl
          if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
      | _, _, _, _ => { st with status := arenaReject }
    else if let some (.jObj ff) := jObjGet? fs kForallE then
      if !jObjKeysAllowedAndNodup ff #[kName, kType, kBody, kBinderInfo] then { st with status := arenaReject }
      else match jObjGet? ff kName, jObjGet? ff kType, jObjGet? ff kBody, jObjGet? ff kBinderInfo with
      | some (.jNat bnm), some (.jNat ty), some (.jNat bd), some (.jStr _) =>
        let nmSl := st.names.idMap.getSlot bnm
        let tySl := st.proofTbl.idMap.getSlot ty
        let bdSl := st.proofTbl.idMap.getSlot bd
        if nmSl == notFound32 || tySl == notFound32 || bdSl == notFound32 then
          { st with status := arenaReject }
        else
          let (ok, pt') := st.proofTbl.bindNode extId 5 tySl bdSl
          if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
      | _, _, _, _ => { st with status := arenaReject }
    else if let some (.jObj ef) := jObjGet? fs kLetE then
      if !jObjKeysAllowedAndNodup ef #[kName, kType, kValue, kBody, kNondep] then { st with status := arenaReject }
      else
        let okNd : Bool := match jObjGet? ef kNondep with
          | none => true | some (.jBool _) => true | _ => false
        if !okNd then { st with status := arenaReject }
        else match jObjGet? ef kName, jObjGet? ef kType, jObjGet? ef kValue, jObjGet? ef kBody with
        | some (.jNat bnm), some (.jNat ty), some (.jNat vl), some (.jNat bd) =>
          let nmSl := st.names.idMap.getSlot bnm
          let tySl := st.proofTbl.idMap.getSlot ty
          let vlSl := st.proofTbl.idMap.getSlot vl
          let bdSl := st.proofTbl.idMap.getSlot bd
          if nmSl == notFound32 || tySl == notFound32 || vlSl == notFound32 || bdSl == notFound32 then
            { st with status := arenaReject }
          else
            let exIdx := st.proofTbl.extra0.size
            let pt1 := { st.proofTbl with
              extra0 := st.proofTbl.extra0.push vlSl
              extra1 := st.proofTbl.extra1.push bdSl }
            let (ok, pt2) := pt1.bindNode extId 6 tySl (UInt32.ofNat exIdx)
            if ok then { st with proofTbl := pt2 } else { st with status := arenaReject }
        | _, _, _, _ => { st with status := arenaReject }
    else if let some (.jObj pf) := jObjGet? fs kProj then
      if !jObjKeysAllowedAndNodup pf #[kTypeName, kIdx, kStruct] then { st with status := arenaReject }
      else match jObjGet? pf kTypeName, jObjGet? pf kIdx, jObjGet? pf kStruct with
      | some (.jNat tnm), some (.jNat fIdx), some (.jNat sub) =>
        let tnmSl := st.names.idMap.getSlot tnm
        let subSl := st.proofTbl.idMap.getSlot sub
        if tnmSl == notFound32 || subSl == notFound32 then { st with status := arenaReject }
        else
          let exIdx := st.proofTbl.extra0.size
          let pt1 := { st.proofTbl with
            extra0 := st.proofTbl.extra0.push subSl
            extra1 := st.proofTbl.extra1.push tnmSl }
          let (ok, pt2) := pt1.bindNode extId 7 (UInt32.ofNat fIdx) (UInt32.ofNat exIdx)
          if ok then { st with proofTbl := pt2 } else { st with status := arenaReject }
      | _, _, _ => { st with status := arenaReject }
    else if let some (.jStr ns) := jObjGet? fs kNatVal then
      let (okN, v, pEnd) := parseJsonNat ns ns.size 0 38654705
      if !okN || !Nat.beq pEnd ns.size then { st with status := arenaReject }
      else
        let pIdx := st.proofTbl.natPool.size
        let pt1 := { st.proofTbl with natPool := st.proofTbl.natPool.push v }
        let (ok, pt2) := pt1.bindNode extId 8 (UInt32.ofNat pIdx) 0
        if ok then { st with proofTbl := pt2 } else { st with status := arenaReject }
    else if let some (.jStr sb) := jObjGet? fs kStrVal then
      let sIdx := st.proofTbl.strOff.size
      let sOff := st.proofTbl.strBytes.size
      let pt1 := { st.proofTbl with
        strOff   := st.proofTbl.strOff.push (UInt32.ofNat sOff)
        strLen   := st.proofTbl.strLen.push (UInt32.ofNat sb.size)
        strBytes := appendU8ArrLoop sb sb.size 0 st.proofTbl.strBytes }
      let (ok, pt2) := pt1.bindNode extId 9 (UInt32.ofNat sIdx) 0
      if ok then { st with proofTbl := pt2 } else { st with status := arenaReject }
    else if let some (.jStr hb) := jObjGet? fs kByteArrayVal then
      if !Nat.beq (hb.size % 2) 0 || !isValidHexByteStrLoop hb hb.size 0 then
        { st with status := arenaReject }
      else
        let (ok, pt') := st.proofTbl.bindNode extId 11 0 0
        if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
    else if let some (.jObj mf) := jObjGet? fs kMData then
      match jObjGet? mf kExpr with
      | some (.jNat sub) =>
        let subSl := st.proofTbl.idMap.getSlot sub
        if subSl == notFound32 then { st with status := arenaReject }
        else
          let (ok, pt') := st.proofTbl.bindNode extId 10 subSl 0
          if ok then { st with proofTbl := pt' } else { st with status := arenaReject }
      | _ => { st with status := arenaReject }
    else { st with status := arenaReject }
  | _ => { st with status := arenaReject }

/-! ## Inductive Block Validation & Verified `IxCK.Kernel.Checker.Native` Installation (Fix #2!) -/

def parseHintVal : JVal → Bool × ReducibilityHint × UInt32 × UInt32
  | .jStr bs =>
    if eqBytesArr bs kOpaque then (true, .opaque, hintOpaque, 0)
    else if eqBytesArr bs kAbbrev then (true, .abbrev, hintAbbrev, 0)
    else (false, .opaque, 0, 0)
  | .jObj fs =>
    match jObjGet? fs kRegular with
    | some (.jNat h) => (Nat.blt h 0x100000000, .regular h, hintRegular, UInt32.ofNat h)
    | _ => (false, .opaque, 0, 0)
  | _ => (false, .opaque, 0, 0)

def parseQuotKind : Array UInt8 → Option QuotKind
  | bs =>
    if eqBytesArr bs kType then some .type
    else if eqBytesArr bs kCtor then some .ctor
    else if eqBytesArr bs kLift then some .lift
    else if eqBytesArr bs kInd then some .ind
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
  let f0 := jObjGet? fs kIsImpredicative
  let f1 := jObjGet? fs kIsK
  let f2 := jObjGet? fs kHasProjections
  let f3 := jObjGet? fs kHasEta
  let f4 := jObjGet? fs kHasLargeElim
  match f0, f1, f2, f3, f4 with
  | some (.jBool b0), some (.jBool b1), some (.jBool b2), some (.jBool b3), some (.jBool b4) =>
    (arenaAccept, true, b0, b1, b2, b3, b4)
  | none, none, none, none, none =>
    (arenaAccept, false, false, false, false, false, false)
  | _, _, _, _, _ =>
    (arenaReject, false, false, false, false, false, false)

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

def parseIndTypesLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32) :
    Nat → Nat → Array ParsedIndType → UInt32 × Array ParsedIndType
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match arr.getD i .jNull with
      | .jObj fs =>
        if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kNumParams, kNumIndices,
            kAll, kCtors, kNumNested, kIsRec, kIsUnsafe, kIsReflexive,
            kIsImpredicative, kIsK, kHasProjections, kHasEta, kHasLargeElim] then
          (arenaReject, acc)
        else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
              jObjGet? fs kNumParams, jObjGet? fs kAll, jObjGet? fs kCtors,
              jObjGet? fs kIsUnsafe with
        | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt),
          some (.jNat nP), some (.jArr allArr), some (.jArr ctorsArr),
          some (.jBool isUns) =>
          let nmSl := st.names.idMap.getSlot nmExt
          let tySl := st.proofTbl.idMap.getSlot tyExt
          let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
          let (okA, allS) := extractNameSlotArrLoop st.names allArr allArr.size 0 (emptyU32 allArr.size)
          let (okC, ctS) := extractNameSlotArrLoop st.names ctorsArr ctorsArr.size 0 (emptyU32 ctorsArr.size)
          let (stFl, hasFl, bIm, bK, bPr, bEt, bLg) := checkTypeFlagsField fs
          let nNest := match jObjGet? fs kNumNested with | some (.jNat nn) => nn | _ => 0
          if nmSl == notFound32 || tySl == notFound32 || !okL || !okA || !okC ||
             !u32ArrNodupLoop lps lps.size 0 || stFl != arenaAccept then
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
        | _, _, _, _, _, _, _ => (arenaReject, acc)
      | _ => (arenaReject, acc)

def parseIndCtorsLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32) :
    Nat → Nat → Array ParsedIndCtor → UInt32 × Array ParsedIndCtor
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match arr.getD i .jNull with
      | .jObj fs =>
        if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kInduct, kCidx,
            kNumParams, kNumFields, kIsUnsafe] then
          (arenaReject, acc)
        else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
              jObjGet? fs kNumParams, jObjGet? fs kNumFields, jObjGet? fs kIsUnsafe with
        | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt),
          some (.jNat nP), some (.jNat nF), some (.jBool isUns) =>
          let nmSl := st.names.idMap.getSlot nmExt
          let tySl := st.proofTbl.idMap.getSlot tyExt
          let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
          let cidxOpt : Option Nat := match jObjGet? fs kCidx with | some (.jNat c) => some c | _ => none
          let (okInd, inductOpt) : Bool × Option UInt32 :=
            match jObjGet? fs kInduct with
            | none => (true, none)
            | some (.jNat inExt) =>
              let sl := st.names.idMap.getSlot inExt
              if sl == notFound32 then (false, none) else (true, some sl)
            | _ => (false, none)
          if nmSl == notFound32 || tySl == notFound32 || !okL || !okInd ||
             !u32ArrNodupLoop lps lps.size 0 then
            (arenaReject, acc)
          else if isUns then (arenaDecline, acc)
          else
            let lpNums := mapIndLvlParamNums ty0Lps lps
            let (stE, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stE != arenaAccept then (stE, acc)
            else
              let recC : ParsedIndCtor := ⟨nmSl, lps, lpNums, tyE, nP, nF, cidxOpt, inductOpt⟩
              parseIndCtorsLoop st arr ty0Lps rem (i + 1) (acc.push recC)
        | _, _, _, _, _, _ => (arenaReject, acc)
      | _ => (arenaReject, acc)

def parseIndRecRulesLoop (st : ExportLoadState) (rArr : Array JVal)
    (lps lpNums : Array UInt32) (isK : Bool) :
    Nat → Nat → List (RecRule .anon) → List (RecRule .anon) →
    UInt32 × List (RecRule .anon) × List (RecRule .anon)
  | 0, _, accPin, accChk => (arenaAccept, accPin.reverse, accChk.reverse)
  | rem + 1, i, accPin, accChk =>
    if Nat.ble rArr.size i then (arenaAccept, accPin.reverse, accChk.reverse)
    else match rArr.getD i .jNull with
      | .jObj rfs =>
        if !jObjKeysAllowedAndNodup rfs #[kCtor, kNfields, kRhs] then (arenaReject, [], [])
        else match jObjGet? rfs kCtor, jObjGet? rfs kNfields, jObjGet? rfs kRhs with
        | some (.jNat cExt), some (.jNat nf), some (.jNat rhsExt) =>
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
        | _, _, _ => (arenaReject, [], [])
      | _ => (arenaReject, [], [])

def parseIndRecsLoop (st : ExportLoadState) (arr : Array JVal) (ty0Lps : Array UInt32)
    (tyNames : Array UInt32) :
    Nat → Nat → Array ParsedIndRec → UInt32 × Array ParsedIndRec
  | 0, _, acc => (arenaAccept, acc)
  | rem + 1, i, acc =>
    if Nat.ble arr.size i then (arenaAccept, acc)
    else match arr.getD i .jNull with
      | .jObj fs =>
        if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kAll, kNumParams,
            kNumIndices, kNumMotives, kNumMinors, kRules, kK, kIsUnsafe] then
          (arenaReject, acc)
        else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
              jObjGet? fs kNumParams, jObjGet? fs kNumMotives, jObjGet? fs kNumMinors,
              jObjGet? fs kNumIndices, jObjGet? fs kK, jObjGet? fs kRules,
              jObjGet? fs kAll, jObjGet? fs kIsUnsafe with
        | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt),
          some (.jNat nP), some (.jNat nMo), some (.jNat nMi),
          some (.jNat nIx), some (.jBool isK), some (.jArr rulesArr),
          some (.jArr allArr), some (.jBool isUns) =>
          let nmSl := st.names.idMap.getSlot nmExt
          let tySl := st.proofTbl.idMap.getSlot tyExt
          let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
          let (okA, allS) := extractNameSlotArrLoop st.names allArr allArr.size 0 (emptyU32 allArr.size)
          if nmSl == notFound32 || tySl == notFound32 || !okL || !okA ||
             !u32ArrNodupLoop lps lps.size 0 || !u32ArrEq allS tyNames then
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
        | _, _, _, _, _, _, _, _, _, _, _ => (arenaReject, acc)
      | _ => (arenaReject, acc)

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
        let (ok, ordered) := fillArr 0 rd.recCls (Array.replicate m default) (mkFillU8 m 0)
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

def kindsHasRec (kinds : List (List (List NestFieldKind))) : Bool :=
  kinds.any fun ms => ms.any fun cs => cs.any fun fk =>
    match fk with
    | .ordinary => false
    | _ => true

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
          let rules' := rules.map fun rl =>
            { rl with
              k   := rl.k && t0.fIsK
              eta := rl.eta && t0.fHasEta }
          go rest (.recInfo cv mI rP rules' :: acc)
        | _ => go rest (ci :: acc)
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
  { st with phaseADeclined := true }

/-- Full verified Phase-A validation & installation of an `{"inductive": ...}` block through
`validateInd` + exact block level-params + recursor reordering + `targetRecPins` name-set check
+ `IndFlags` validation + `IxCK.Kernel.Checker.Native`! -/
def processExportInductive (st : ExportLoadState) (tysArr ctorsArr recsArr : Array JVal)
    (syntaxOnly : Bool := false) : ExportLoadState :=
  if Nat.beq tysArr.size 0 then { st with status := arenaReject }
  else
    let (stT, tys) := parseIndTypesLoop st tysArr (emptyU32 0) tysArr.size 0 #[]
    if stT == arenaReject then { st with status := arenaReject }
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
      if !flagsAgree then { st with status := arenaReject }
      else if !npsAgree then markPhaseADeclined st
      else
        -- Verify every type's `all` list equals `tyNames` in order
        let rec chkAlls : Nat → Nat → Bool
          | 0, _ => true
          | r + 1, i =>
            if Nat.ble tys.size i then true
            else if !u32ArrEq (tys.getD i default).allSlots tyNames then false
            else chkAlls r (i + 1)
        if !chkAlls tys.size 0 then { st with status := arenaReject }
        else
          let (stC, ctsRaw) := parseIndCtorsLoop st ctorsArr t0.lps ctorsArr.size 0 #[]
          if stC == arenaReject then { st with status := arenaReject }
          else if stC == arenaDecline then markPhaseADeclined st
          else
            -- Gather flattened listed constructor names & order constructors in `types[].ctors` order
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
              { st with status := arenaReject }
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
              if !okOrd then { st with status := arenaReject }
              else
                let (stR, rcsRaw) := parseIndRecsLoop st recsArr t0.lps tyNames recsArr.size 0 #[]
                if stR == arenaReject then { st with status := arenaReject }
                else if stR == arenaDecline then markPhaseADeclined st
                else
                  -- Non-nested recursor count checks (matches `con-leche/ExportC.lean` task #271!)
                  let okRecCounts : Bool :=
                    if isNested then true
                    else
                      let rec chkRec : Nat → Nat → Bool
                        | 0, _ => true
                        | r + 1, i =>
                          if Nat.ble rcsRaw.size i then true
                          else
                            let rc := rcsRaw.getD i default
                            if !Nat.beq rc.numParams nPd ||
                               !Nat.beq rc.numMotives tys.size ||
                               !Nat.beq rc.numMinors ctsOrd.size then false
                            else
                              let rec chkIdx : Nat → Nat → Bool
                                | 0, _ => true
                                | r2 + 1, ti =>
                                  if Nat.ble tys.size ti then true
                                  else
                                    let t := tys.getD ti default
                                    if st.names.isRecOfSlot rc.nameSlot t.nameSlot then
                                      match t.typeExpr.piSortTeleLen? with
                                      | some n => Nat.beq (nPd + rc.numIndices) n
                                      | none => true
                                    else chkIdx r2 (ti + 1)
                              if !chkIdx tys.size 0 then false
                              else chkRec r (i + 1)
                      chkRec rcsRaw.size 0
                  if !okRecCounts then { st with status := arenaReject }
                  else if syntaxOnly then st
                  else if Nat.beq rcsRaw.size 0 then { st with status := arenaReject }
                  else
                    -- Exact block level-parameter checks BEFORE basis pin match!
                    -- Kills `basis_eq_rec_swapped_names_bad`, `basis_eq_refl_other_name_bad`, `ind_ctor_levels_use`!
                    let okTyLps : Bool :=
                      let rec goTL : Nat → Nat → Bool
                        | 0, _ => true
                        | r + 1, i =>
                          if Nat.ble tys.size i then true
                          else if !u32ArrEq (tys.getD i default).lps t0.lps then false
                          else goTL r (i + 1)
                      goTL tys.size 0
                    let okCtLps : Bool :=
                      let rec goCL : Nat → Nat → Bool
                        | 0, _ => true
                        | r + 1, i =>
                          if Nat.ble ctsOrd.size i then true
                          else if !u32ArrEq (ctsOrd.getD i default).lps t0.lps then false
                          else goCL r (i + 1)
                      goCL ctsOrd.size 0
                    let r0 := rcsRaw.getD 0 default
                    let r0IsLarge := u32ArrTailEq r0.lps t0.lps &&
                      findLvlParamIdxLoop t0.lps (r0.lps.getD 0 notFound32) t0.lps.size 0 == notFound32
                    let r0IsSmall := u32ArrEq r0.lps t0.lps
                    let okRecLps : Bool :=
                      if !r0IsLarge && !r0IsSmall then false
                      else
                        let rec goRL : Nat → Nat → Bool
                          | 0, _ => true
                          | r + 1, i =>
                            if Nat.ble rcsRaw.size i then true
                            else if !u32ArrEq (rcsRaw.getD i default).lps r0.lps then false
                            else goRL r (i + 1)
                        goRL rcsRaw.size 0
                    if !okTyLps || !okCtLps || !okRecLps then { st with status := arenaReject }
                    else
                      -- Check no former/ctor/rec hijacks a reserved certified Nat-op / trust / sorryAx name!
                      let okNoRes : Bool :=
                        let rec chkT : Nat → Nat → Bool
                          | 0, _ => true
                          | r + 1, i =>
                            if Nat.ble tys.size i then true
                            else if isReservedNonDefKey (st.names.keyOfSlot (tys.getD i default).nameSlot.toNat) then false
                            else chkT r (i + 1)
                        let rec chkC : Nat → Nat → Bool
                          | 0, _ => true
                          | r + 1, i =>
                            if Nat.ble ctsOrd.size i then true
                            else if isReservedNonDefKey (st.names.keyOfSlot (ctsOrd.getD i default).nameSlot.toNat) then false
                            else chkC r (i + 1)
                        let rec chkR : Nat → Nat → Bool
                          | 0, _ => true
                          | r + 1, i =>
                            if Nat.ble rcsRaw.size i then true
                            else if isReservedNonDefKey (st.names.keyOfSlot (rcsRaw.getD i default).nameSlot.toNat) then false
                            else chkR r (i + 1)
                        chkT tys.size 0 && chkC ctsOrd.size 0 && chkR rcsRaw.size 0
                      if !okNoRes then { st with status := arenaReject }
                      else
                        -- Reorder recursors into canonical motive class order `0 .. M-1`!
                        let memberNames : List (Key .anon) :=
                          let rec goMN : Nat → Nat → List (Key .anon) → List (Key .anon)
                            | 0, _, acc => acc.reverse
                            | r + 1, i, acc =>
                              if Nat.ble tys.size i then acc.reverse
                              else goMN r (i + 1) (st.names.keyOfSlot (tys.getD i default).nameSlot.toNat :: acc)
                          goMN tys.size 0 []
                        let rcs := reorderIndRecsByClass st.names st.nativeTrie memberNames nPd rcsRaw
                        -- Assemble `blockForPin` (placeholder `k=false`) and `blockForChk` (stream `k`)
                        let mkIndList := fun () =>
                          let rec goInd : Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
                            | 0, _, acc => acc.reverse
                            | r + 1, i, acc =>
                              if Nat.ble tys.size i then acc.reverse
                              else
                                let t := tys.getD i default
                                let cv : ConstantVal .anon :=
                                  ⟨st.names.keyOfSlot t.nameSlot.toNat,
                                   u32ArrToNatListLoop t.lpNums t.lpNums.size 0 [], t.typeExpr⟩
                                goInd r (i + 1) (.indInfo cv default :: acc)
                          goInd tys.size 0 []
                        let mkCtorList := fun () =>
                          let rec goCtor : Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
                            | 0, _, acc => acc.reverse
                            | r + 1, i, acc =>
                              if Nat.ble ctsOrd.size i then acc.reverse
                              else
                                let c := ctsOrd.getD i default
                                let cv : ConstantVal .anon :=
                                  ⟨st.names.keyOfSlot c.nameSlot.toNat,
                                   u32ArrToNatListLoop c.lpNums c.lpNums.size 0 [], c.typeExpr⟩
                                goCtor r (i + 1) (.ctorInfo cv c.numParams c.numFields :: acc)
                          goCtor ctsOrd.size 0 []
                        let mkRecList := fun (useChk : Bool) =>
                          let rec goRec : Nat → Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon)
                            | 0, _, acc => acc.reverse
                            | r + 1, i, acc =>
                              if Nat.ble rcs.size i then acc.reverse
                              else
                                let rc := rcs.getD i default
                                let cv : ConstantVal .anon :=
                                  ⟨st.names.keyOfSlot rc.nameSlot.toNat,
                                   u32ArrToNatListLoop rc.lpNums rc.lpNums.size 0 [], rc.typeExpr⟩
                                let rP := rc.numParams + rc.numMotives + rc.numMinors
                                let mI := rP + rc.numIndices
                                let rls := if useChk then rc.rulesChk else rc.rulesPin
                                goRec r (i + 1) (.recInfo cv mI rP rls :: acc)
                          goRec rcs.size 0 []
                        let indCis := mkIndList ()
                        let ctorCis := mkCtorList ()
                        let blockForPin := indCis ++ ctorCis ++ mkRecList false
                        let blockForChk := indCis ++ ctorCis ++ mkRecList true
                        let ng := st.names.nsGroup.getD t0.nameSlot.toNat 1
                        let startLim := st.declSeq
                        -- Step 1: Verified `hIndShapeOkC`
                        let (shapeOk, cache0, lc0) :=
                          hIndShapeOkC st.nativeCtx st.nativeLimit blockForChk st.nativeCache st.nativeLC
                        if !shapeOk then { st with status := arenaReject }
                        else
                          -- Step 2: Check pinned basis block (`Eq`, `Nat`, `PUnit`, `Empty`, `False`)
                          match basisPinHitFO blockForPin with
                          | some kind =>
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
                            if rc0.isK != expectedK || !basisFlagsOk then { st with status := arenaReject }
                            else
                              let st0N : CachedCheckState .anon :=
                                ⟨st.nativeCtx, st.nativeLimit, Env.empty, st.nativeTrie,
                                 cache0, lc0, st.nativeUC, DualArena.ofEmpty 32⟩
                              match seqInstallBasis st0N kind with
                              | .error _ => { st with status := arenaReject }
                              | .ok st1N =>
                                let st' := { st with
                                  nativeCtx   := st1N.ctx
                                  nativeLimit := st1N.limit
                                  nativeTrie  := st1N.indTrie
                                  nativeCache := st1N.cache
                                  nativeLC    := st1N.lc
                                  nativeUC    := st1N.uc }
                                mirrorNativeConstList st' kind.declsA startLim ng
                          | none =>
                            if !checkRecNamesExact st.names tys rcs then
                              { st with status := arenaReject }
                            else if !declAnchorOkFO (.indDecl blockForChk nPd) then
                              let status := checkShapelessFormersLoop st blockForChk cache0 lc0 st.nativeUC
                              if status == arenaDecline then markPhaseADeclined st
                              else { st with status := arenaReject }
                            else if !indParamsOkFO nPd blockForChk then
                              { st with status := arenaReject }
                            else
                              match blockParts?FO nPd blockForChk with
                              | none =>
                                let status := checkShapelessFormersLoop st blockForChk cache0 lc0 st.nativeUC
                                if status == arenaDecline then markPhaseADeclined st
                                else { st with status := arenaReject }
                              | some p =>
                                match checkExportIndBlock st.names tys rcs st.nativeTrie blockForChk p st.nativeCtx.natOps with
                                | none => { st with status := arenaReject }
                                | some added =>
                                  if !hAddedNoBackAux st.nativeCtx st.nativeLimit added then
                                    { st with status := arenaReject }
                                  else
                                    match seqInstallList st.nativeCtx st.nativeLimit Env.empty st.nativeTrie lc0 added.reverse with
                                    | .error _ => { st with status := arenaReject }
                                    | .ok (ctx', limit', _, indTrie', lc') =>
                                      if !hAddedRecCtorsOk ctx' limit' added then
                                        { st with status := arenaReject }
                                      else
                                        -- Verify every stream recursor's `k` flag agrees with generated `recInfo`!
                                        let rec chkRecK : Nat → Nat → Bool
                                          | 0, _ => true
                                          | r + 1, i =>
                                            if Nat.ble rcs.size i then true
                                            else
                                              let rc := rcs.getD i default
                                              let rk := st.names.keyOfSlot rc.nameSlot.toNat
                                              let expK : Bool :=
                                                if t0.hasFlags then
                                                  if Nat.beq i 0 then t0.fIsK else false
                                                else
                                                  match ctx'.indexedFind? limit' rk with
                                                  | some (.recInfo _ _ _ _ isKGen) => isKGen
                                                  | _ => false
                                              if rc.isK == expK then chkRecK r (i + 1) else false
                                        if !chkRecK rcs.size 0 then
                                          { st with status := arenaReject }
                                        else
                                          let st' := { st with
                                            nativeCtx   := ctx'
                                            nativeLimit := limit'
                                            nativeTrie  := indTrie'
                                            nativeCache := cache0
                                            nativeLC    := lc' }
                                          mirrorNativeConstList st' added.reverse startLim ng

/-! ## Declaration Dispatch (`def`, `thm`, `opaque`, `axiom`, `quot`, `inductive`) -/

def processExportDecl (st : ExportLoadState) (tag : Array UInt8) (body : JVal)
    (syntaxOnly : Bool := false) : ExportLoadState :=
  match body with
  | .jObj fs =>
    if eqBytesArr tag kDef then
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kHints, kSafety, kAll] then
        { st with status := arenaReject }
      else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
            jObjGet? fs kValue, jObjGet? fs kSafety with
      | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt), some (.jNat valExt),
        some (.jStr saf) =>
        let (okH, hintK, hKind, hHeight) := match jObjGet? fs kHints with
          | none => (true, ReducibilityHint.opaque, hintOpaque, (0 : UInt32))
          | some hv => parseHintVal hv
        let nmSl := st.names.idMap.getSlot nmExt
        let tySl := st.proofTbl.idMap.getSlot tyExt
        let valSl := st.proofTbl.idMap.getSlot valExt
        let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
        if !okH || nmSl == notFound32 || tySl == notFound32 || valSl == notFound32 ||
           !okL || !u32ArrNodupLoop lps lps.size 0 then
          { st with status := arenaReject }
        else if syntaxOnly then st
        else if !eqBytesArr saf kSafe then markPhaseADeclined st
        else
          let key := st.names.keyOfSlot nmSl.toNat
          if keyIsCompilerTrustFO key || keyEqArr key sorryAxName ||
             (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
             keyListContainsFO reservedBasisNames key ||
             keyIsProjFnShapeFO key then
            { st with status := arenaReject }
          else
            let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
            let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
            let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stT == arenaReject then { st with status := arenaReject }
            else if stT == arenaDecline then markPhaseADeclined st
            else
              let (stV, valE, valH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask valSl.toNat
              if stV == arenaReject then { st with status := arenaReject }
              else if stV == arenaDecline then markPhaseADeclined st
              else
                let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
                let d : Declaration .anon := .defnDecl cvRaw valE hintK
                let ng := st.names.nsGroup.getD nmSl.toNat 1
                if !declAnchorOkFO d then
                  match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                      cvRaw st.nativeCache st.nativeLC st.nativeUC with
                  | .error _ => { st with status := arenaReject }
                  | .ok _ => markPhaseADeclined st
                else if keyListContainsFO natOpNames key then
                  -- Structural `Nat` op (`Nat.pred..Nat.ble`): certify synchronously in Phase A!
                  match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                      cvRaw st.nativeCache st.nativeLC st.nativeUC with
                  | .error _ => { st with status := arenaReject }
                  | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
                    if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH then
                      { st with status := arenaReject }
                    else
                      let ⟨resOk, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
                      if !resOk then { st with status := arenaReject }
                      else match annotateCached exportPhaseAFuel st.nativeCtx false 0 valH c1a with
                        | .err => { st with status := arenaReject }
                        | .ok jvH c2 =>
                          if !hAllLevelParamsDefined cv'.levelParams jvH then
                            { st with status := arenaReject }
                          else match inferCached exportPhaseAFuel st.nativeCtx 0 jvH c2 with
                            | .err => { st with status := arenaReject }
                            | .ok vtype c3 =>
                              match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vtype tyH' c3 with
                              | .ok true c4 =>
                                let (jv, uc2) := hUnliftIfChanged valE valH jvH uc1
                                let ci : ConstantInfo .anon := .defnInfo cv' jv hintK
                                let hci : HConstInfo .anon := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hintK
                                let limit2 := st.nativeLimit + 1
                                let ctx2 := (st.nativeCtx.insertSlot (UInt32.ofNat limit2) hci).refreshCaps limit2
                                if !(hNatOpGuard ctx2 limit2 cv'.name &&
                                     hAllNatOpStoredOk ctx2 limit2 (natOpDepsFO cv'.name)) then
                                  markPhaseADeclined st
                                else
                                  let eqs := (substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name)).map
                                    fun (p : Expr .anon × Expr .anon) => (HExpr.ofExpr p.1, HExpr.ofExpr p.2)
                                  if !hAllNatOpEqsResolveAt st.nativeCtx st.nativeLimit eqs then
                                    markPhaseADeclined st
                                  else match certifyNatEqsCached exportPhaseAFuel st.nativeCtx eqs c4 with
                                    | .ok true c5 =>
                                      let opBit := match roleToCid? (match key with | .role r => r | _ => .nat) with
                                        | some c => capBitNatOp (natOpIdxOfCid c)
                                        | none => (0 : UInt32)
                                      let st1 := { st with
                                        nativeCtx   := ctx2
                                        nativeLimit := limit2
                                        nativeTrie  := st.nativeTrie.overlay ci
                                        nativeCache := c5
                                        nativeLC    := lc1
                                        nativeUC    := uc2
                                        natOpCount  := st.natOpCount + (1 : UInt32)
                                        natOpBits   := st.natOpBits ||| opBit }
                                      mirrorNativeConstList st1 [ci] st.declSeq ng
                                    | _ => markPhaseADeclined st
                              | _ => { st with status := arenaReject }
                else
                  -- Ordinary `def`: annotate `tyH` & `valH` once in Phase A, queue Phase-B check!
                  if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                     !hAllLevelParamsDefined lpList tyH ||
                     !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                     !hAllLevelParamsDefined lpList valH then
                    { st with status := arenaReject }
                  else
                    let c0 := st.nativeCache.bumpIntern
                    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit tyH c0
                    if !tyResOk then { st with status := arenaReject }
                    else
                      let (okTyA, tyA, c1) : Bool × HExpr .anon × CheckCache .anon :=
                        if !HExpr.hasBLP tyH then (true, tyH, c0a)
                        else match annotateCached exportPhaseAFuel st.nativeCtx false 0 tyH c0a with
                          | .err => (false, tyH, c0a)
                          | .ok ta c' => (hAllLevelParamsDefined lpList ta, ta, c')
                      if !okTyA then { st with status := arenaReject }
                      else
                        let ⟨valResOk, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
                        if !valResOk then { st with status := arenaReject }
                        else
                          let (okValA, valA, c2) : Bool × HExpr .anon × CheckCache .anon :=
                            if !HExpr.hasBLP valH then (true, valH, c1a)
                            else match annotateCached exportPhaseAFuel st.nativeCtx false 0 valH c1a with
                              | .err => (false, valH, c1a)
                              | .ok va c' => (hAllLevelParamsDefined lpList va, va, c')
                          if !okValA then { st with status := arenaReject }
                          else
                            let (tyRawA, uc1) := hUnliftIfChanged tyE tyH tyA st.nativeUC
                            let (valRawA, uc2) := hUnliftIfChanged valE valH valA uc1
                            let limit' := st.nativeLimit + 1
                            let hci : HConstInfo .anon := .defnInfo ⟨key, lpList, tyA⟩ valA hintK
                            let ci : ConstantInfo .anon := .defnInfo ⟨key, lpList, tyRawA⟩ valRawA hintK
                            let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                            let trie' := st.nativeTrie.overlay ci
                            let (st1, cid) := ensureCidForKey st key
                            let (okTe, env1, tyId, dm1) := internKernelHExprToEnv st1.keyToCid 16384 tyA st1.env 0
                            let (okVe, env2, valId, dm2) :=
                              if okTe then internKernelHExprToEnv st1.keyToCid 16384 valA env1 dm1
                              else (false, env1, nullHandle, dm1)
                            let lim := st1.declSeq
                            let capsBefore := st1.curCaps
                            let myKey := computeSchedKey lim ng dm2
                            let safeTyId := if okTe then tyId else nullHandle
                            let safeValId := if okTe && okVe then valId else nullHandle
                            let env3 := installConstWithMasks env2 cid key ckindDefn hKind (okTe && okVe)
                              (UInt32.ofNat lps.size) safeTyId safeValId hHeight 0 lim myKey capsBefore
                            let lOff := st1.taskLpsPool.size
                            let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                            let fbBit : UInt32 := if okTe && okVe then 0 else taskFlagNeedsFallback
                            let tFlags := taskFlagIsDefn ||| taskFlagSrcExport ||| fbBit
                            let tasks' := env3.tasks.pushTask cid lim capsBefore tFlags valSl tySl
                            refreshExportCaps
                              { st1 with
                                declSeq       := lim + (1 : UInt32)
                                env           := { env3 with tasks := tasks' }
                                nativeCtx     := ctx'
                                nativeLimit   := limit'
                                nativeTrie    := trie'
                                nativeCache   := c2
                                nativeUC      := uc2
                                taskNs        := st1.taskNs.push ng
                                taskLpsOff    := st1.taskLpsOff.push (UInt32.ofNat lOff)
                                taskLpsLen    := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                                taskLpsPool   := lPool'
                                taskInertMask := st1.taskInertMask.push st1.inertDeclMask
                                taskTyH       := st1.taskTyH.push tyA
                                taskValH      := st1.taskValH.push valA }
      | _, _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kThm then
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kAll] then
        { st with status := arenaReject }
      else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kValue with
      | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt), some (.jNat valExt) =>
        let nmSl := st.names.idMap.getSlot nmExt
        let tySl := st.proofTbl.idMap.getSlot tyExt
        let valSl := st.proofTbl.idMap.getSlot valExt
        let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
        if nmSl == notFound32 || tySl == notFound32 || valSl == notFound32 ||
           !okL || !u32ArrNodupLoop lps lps.size 0 then
          { st with status := arenaReject }
        else if syntaxOnly then st
        else
          let key := st.names.keyOfSlot nmSl.toNat
          if isReservedNonDefKey key ||
             (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
             keyListContainsFO reservedBasisNames key ||
             keyIsProjFnShapeFO key then
            { st with status := arenaReject }
          else
            let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
            let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
            let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stT == arenaReject then { st with status := arenaReject }
            else if stT == arenaDecline then markPhaseADeclined st
            else
              let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
              if !declAnchorOkFO (.thmDecl cvRaw (.bvar 0)) then
                match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                    cvRaw st.nativeCache st.nativeLC st.nativeUC with
                | .error _ => { st with status := arenaReject }
                | .ok _ => markPhaseADeclined st
              else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                      !hAllLevelParamsDefined lpList tyH then
                { st with status := arenaReject }
              else
                let c0 := st.nativeCache.bumpIntern
                let ⟨tyResOk, c0a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit tyH c0
                if !tyResOk then { st with status := arenaReject }
                else
                  let (okTyA, tyA, tyRawA, c1, uc1) : Bool × HExpr .anon × Expr .anon × CheckCache .anon × UnliftCache .anon :=
                    match hThmFastAnnot? tyH with
                    | some tyFast => (true, tyFast, exprThmFastAnnot tyE, c0a, st.nativeUC)
                    | none =>
                      match annotateCached exportPhaseAFuel st.nativeCtx false 0 tyH c0a with
                      | .err => (false, tyH, tyE, c0a, st.nativeUC)
                      | .ok ta c' =>
                        if !hAllLevelParamsDefined lpList ta then (false, ta, tyE, c', st.nativeUC)
                        else
                          let (tr, u1) := hUnliftIfChanged tyE tyH ta st.nativeUC
                          (true, ta, tr, c', u1)
                  if !okTyA then { st with status := arenaReject }
                  else
                    let limit' := st.nativeLimit + 1
                    let hci : HConstInfo .anon := .thmInfo ⟨key, lpList, tyA⟩ (HExpr.mkBVar 0)
                    let ci : ConstantInfo .anon := .thmInfo ⟨key, lpList, tyRawA⟩ (.bvar 0)
                    let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                    let trie' := st.nativeTrie.overlay ci
                    let (st1, cid) := ensureCidForKey st key
                    let (okTe, env1, tyId, dm1) := internKernelHExprToEnv st1.keyToCid 16384 tyA st1.env 0
                    let ng := st1.names.nsGroup.getD nmSl.toNat 1
                    let lim := st1.declSeq
                    let capsBefore := st1.curCaps
                    let myKey := computeSchedKey lim ng dm1
                    let safeTyId := if okTe then tyId else nullHandle
                    let env2 := installConstWithMasks env1 cid key ckindThm hintOpaque false
                      (UInt32.ofNat lps.size) safeTyId nullHandle 0 0 lim myKey capsBefore
                    let lOff := st1.taskLpsPool.size
                    let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                    let fbBit : UInt32 := if okTe then 0 else taskFlagNeedsFallback
                    let tFlags := taskFlagIsThm ||| taskFlagSrcExport ||| fbBit
                    let tasks' := env2.tasks.pushTask cid lim capsBefore tFlags valSl tySl
                    refreshExportCaps
                      { st1 with
                        declSeq       := lim + (1 : UInt32)
                        env           := { env2 with tasks := tasks' }
                        nativeCtx     := ctx'
                        nativeLimit   := limit'
                        nativeTrie    := trie'
                        nativeCache   := c1
                        nativeUC      := uc1
                        taskNs        := st1.taskNs.push ng
                        taskLpsOff    := st1.taskLpsOff.push (UInt32.ofNat lOff)
                        taskLpsLen    := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                        taskLpsPool   := lPool'
                        taskInertMask := st1.taskInertMask.push st1.inertDeclMask
                        taskTyH       := st1.taskTyH.push tyA
                        taskValH      := st1.taskValH.push HExpr.dummy }
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kOpaque then
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kValue, kIsUnsafe, kAll] then
        { st with status := arenaReject }
      else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType,
            jObjGet? fs kValue, jObjGet? fs kIsUnsafe with
      | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt), some (.jNat valExt), some (.jBool isUns) =>
        let nmSl := st.names.idMap.getSlot nmExt
        let tySl := st.proofTbl.idMap.getSlot tyExt
        let valSl := st.proofTbl.idMap.getSlot valExt
        let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
        if nmSl == notFound32 || tySl == notFound32 || valSl == notFound32 ||
           !okL || !u32ArrNodupLoop lps lps.size 0 then
          { st with status := arenaReject }
        else if syntaxOnly then st
        else if isUns then markPhaseADeclined st
        else
          let key := st.names.keyOfSlot nmSl.toNat
          if keyIsCompilerTrustAxiomFO key || keyEqArr key sorryAxName ||
             keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key then
            { st with status := arenaReject }
          else
            let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
            let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
            let (stT, tyE, tyH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stT == arenaReject then { st with status := arenaReject }
            else if stT == arenaDecline then markPhaseADeclined st
            else
              let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
              if keyIsCompilerTrustOpaqueFO key then
                -- `Lean.reduceBool` / `Lean.reduceNat` (`EnvModel.reduce_ops`):
                -- Check pin, check witness value types AND equals identity (`fun x => x`);
                -- if so, install as opaque `.axiomInfo` (stuck, never unfolds — `trust_family` = 0,
                -- `trust_native_use` = 1, `trust_reduce_perturbed` = 2)!
                if (anchorMismatch?FO cvRaw).isSome then markPhaseADeclined st
                else if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
                  { st with status := arenaReject }
                else
                  let (stV, _, valH) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask valSl.toNat
                  if stV == arenaReject then { st with status := arenaReject }
                  else if stV == arenaDecline then markPhaseADeclined st
                  else if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                          !hAllLevelParamsDefined lpList valH then
                    { st with status := arenaReject }
                  else match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                      cvRaw st.nativeCache st.nativeLC st.nativeUC with
                    | .error _ => { st with status := arenaReject }
                    | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
                      let ⟨vRes, c1a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1
                      if !vRes then { st with status := arenaReject }
                      else match annotateCached exportPhaseAFuel st.nativeCtx false 0 valH c1a with
                        | .err => { st with status := arenaReject }
                        | .ok vA c2 =>
                          match inferCached exportPhaseAFuel st.nativeCtx 0 vA c2 with
                          | .err => { st with status := arenaReject }
                          | .ok vty c3 =>
                            match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vty tyH' c3 with
                            | .ok true c4 =>
                              -- Identity certificate: `vA ≡ fun (x : ElemTy) => x`!
                              let elemTy : HExpr .anon :=
                                match key with
                                | .role .reduceBool => HExpr.mkConst (.role .bool) []
                                | _ => HExpr.mkConst (.role .nat) []
                              let idLam := HExpr.mkLam elemTy (HExpr.mkBVar 0) { pw := .never }
                              match isDefEqCached exportPhaseAFuel st.nativeCtx 0 vA idLam c4 with
                              | .ok true c5 =>
                                let ci : ConstantInfo .anon := .axiomInfo cvA
                                let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
                                let limit' := st.nativeLimit + 1
                                let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                                let ng := st.names.nsGroup.getD nmSl.toNat 1
                                let st1 := { st with
                                  nativeCtx   := ctx'
                                  nativeLimit := limit'
                                  nativeTrie  := st.nativeTrie.overlay ci
                                  nativeCache := c5
                                  nativeLC    := lc1
                                  nativeUC    := uc1 }
                                mirrorNativeConstList st1 [ci] st.declSeq ng
                              | _ => markPhaseADeclined st
                            | _ => { st with status := arenaReject }
              else if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome ||
                      keyListContainsFO reservedBasisNames key ||
                      keyIsProjFnShapeFO key then
                { st with status := arenaReject }
              else if !declAnchorOkFO (.opaqueDecl cvRaw (.bvar 0)) then
                match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                    cvRaw st.nativeCache st.nativeLC st.nativeUC with
                | .error _ => { st with status := arenaReject }
                | .ok _ => markPhaseADeclined st
              else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                      !hAllLevelParamsDefined lpList tyH then
                { st with status := arenaReject }
              else
                let c0 := st.nativeCache.bumpIntern
                let ⟨tyResOk, c0a⟩ := hConstsResolveAtC st.nativeCtx st.nativeLimit tyH c0
                if !tyResOk then { st with status := arenaReject }
                else
                  let (okTyA, tyA, c1) : Bool × HExpr .anon × CheckCache .anon :=
                    if !HExpr.hasBLP tyH then (true, tyH, c0a)
                    else match annotateCached exportPhaseAFuel st.nativeCtx false 0 tyH c0a with
                      | .err => (false, tyH, c0a)
                      | .ok ta c' => (hAllLevelParamsDefined lpList ta, ta, c')
                  if !okTyA then { st with status := arenaReject }
                  else
                    let (tyRawA, uc1) := hUnliftIfChanged tyE tyH tyA st.nativeUC
                    let limit' := st.nativeLimit + 1
                    let hci : HConstInfo .anon := .axiomInfo ⟨key, lpList, tyA⟩
                    let ci : ConstantInfo .anon := .axiomInfo ⟨key, lpList, tyRawA⟩
                    let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                    let trie' := st.nativeTrie.overlay ci
                    let (st1, cid) := ensureCidForKey st key
                    let (okTe, env1, tyId, dm1) := internKernelHExprToEnv st1.keyToCid 16384 tyA st1.env 0
                    let ng := st1.names.nsGroup.getD nmSl.toNat 1
                    let lim := st1.declSeq
                    let capsBefore := st1.curCaps
                    let myKey := computeSchedKey lim ng dm1
                    let safeTyId := if okTe then tyId else nullHandle
                    let env2 := installConstWithMasks env1 cid key ckindOpaque hintOpaque false
                      (UInt32.ofNat lps.size) safeTyId nullHandle 0 0 lim myKey capsBefore
                    let lOff := st1.taskLpsPool.size
                    let lPool' := appendU32SliceLoop lps lps.size 0 st1.taskLpsPool
                    let fbBit : UInt32 := if okTe then 0 else taskFlagNeedsFallback
                    let tFlags := taskFlagIsOpaque ||| taskFlagSrcExport ||| fbBit
                    let tasks' := env2.tasks.pushTask cid lim capsBefore tFlags valSl tySl
                    refreshExportCaps
                      { st1 with
                        declSeq       := lim + (1 : UInt32)
                        env           := { env2 with tasks := tasks' }
                        nativeCtx     := ctx'
                        nativeLimit   := limit'
                        nativeTrie    := trie'
                        nativeCache   := c1
                        nativeUC      := uc1
                        taskNs        := st1.taskNs.push ng
                        taskLpsOff    := st1.taskLpsOff.push (UInt32.ofNat lOff)
                        taskLpsLen    := st1.taskLpsLen.push (UInt32.ofNat lps.size)
                        taskLpsPool   := lPool'
                        taskInertMask := st1.taskInertMask.push st1.inertDeclMask
                        taskTyH       := st1.taskTyH.push tyA
                        taskValH      := st1.taskValH.push HExpr.dummy }
      | _, _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kAxiom then
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kIsUnsafe] then
        { st with status := arenaReject }
      else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kIsUnsafe with
      | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt), some (.jBool isUns) =>
        let nmSl := st.names.idMap.getSlot nmExt
        let tySl := st.proofTbl.idMap.getSlot tyExt
        let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
        if nmSl == notFound32 || tySl == notFound32 || !okL || !u32ArrNodupLoop lps lps.size 0 then
          { st with status := arenaReject }
        else if syntaxOnly then st
        else if isUns then markPhaseADeclined st
        else
          let key := st.names.keyOfSlot nmSl.toNat
          if keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key ||
             keyIsCompilerTrustOpaqueFO key then
            { st with status := arenaReject }
          else
            let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
            let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
            let (stT, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stT == arenaReject then { st with status := arenaReject }
            else if stT == arenaDecline then markPhaseADeclined st
            else
              let cvRaw : ConstantVal .anon := ⟨key, lpList, tyE⟩
              if keyEqArr key quotSoundName then
                if quotSoundAxiomCanonEqFO cvRaw then st else markPhaseADeclined st
              else if keyIsCompilerTrustAxiomFO key then
                if (anchorMismatch?FO cvRaw).isSome then markPhaseADeclined st
                else if (st.nativeCtx.indexedFind? st.nativeLimit key).isSome then
                  { st with status := arenaReject }
                else
                  let prereqOk : Bool :=
                    match key with
                    | .role .ofReduceBool =>
                      (st.nativeCtx.indexedFind? st.nativeLimit (.role .reduceBool)).isSome
                    | .role .ofReduceNat =>
                      (st.nativeCtx.indexedFind? st.nativeLimit (.role .reduceNat)).isSome
                    | _ => true
                  if !prereqOk then markPhaseADeclined st
                  else match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                      cvRaw st.nativeCache st.nativeLC st.nativeUC with
                    | .error _ => { st with status := arenaReject }
                    | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
                      let ci : ConstantInfo .anon := .axiomInfo cvA
                      let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
                      let limit' := st.nativeLimit + 1
                      let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                      let ng := st.names.nsGroup.getD nmSl.toNat 1
                      let st1 := { st with
                        nativeCtx   := ctx'
                        nativeLimit := limit'
                        nativeTrie  := st.nativeTrie.overlay ci
                        nativeCache := c1
                        nativeLC    := lc1
                        nativeUC    := uc1 }
                      mirrorNativeConstList st1 [ci] st.declSeq ng
              else
                match checkConstantValCached exportPhaseAFuel false st.nativeCtx st.nativeLimit
                    cvRaw st.nativeCache st.nativeLC st.nativeUC with
                | .error _ => { st with status := arenaReject }
                | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
                  if hStdAxiomOk st.nativeCtx st.nativeLimit cvA then
                    let ci : ConstantInfo .anon := .axiomInfo cvA
                    let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
                    let limit' := st.nativeLimit + 1
                    let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                    let ng := st.names.nsGroup.getD nmSl.toNat 1
                    let st1 := { st with
                      nativeCtx   := ctx'
                      nativeLimit := limit'
                      nativeTrie  := st.nativeTrie.overlay ci
                      nativeCache := c1
                      nativeLC    := lc1
                      nativeUC    := uc1 }
                    mirrorNativeConstList st1 [ci] st.declSeq ng
                  else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then
                    markPhaseADeclined st
                  else if keyEqArr cvA.name sorryAxName then
                    -- Tolerated `sorryAx`: type checked, install NOTHING, flip `inertDeclMask` bit 0 so any LATER use declines!
                    { st with
                      inertDeclMask := st.inertDeclMask ||| (1 : UInt32)
                      nativeCache   := c1
                      nativeLC      := lc1
                      nativeUC      := uc1 }
                  else if st.allowAxioms then
                    let ci : ConstantInfo .anon := .axiomInfo cvA
                    let hci : HConstInfo .anon := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
                    let limit' := st.nativeLimit + 1
                    let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                    let ng := st.names.nsGroup.getD nmSl.toNat 1
                    let st1 := { st with
                      nativeCtx   := ctx'
                      nativeLimit := limit'
                      nativeTrie  := st.nativeTrie.overlay ci
                      nativeCache := c1
                      nativeLC    := lc1
                      nativeUC    := uc1 }
                    mirrorNativeConstList st1 [ci] st.declSeq ng
                  else
                    markPhaseADeclined st
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kQuot then
      if !jObjKeysAllowedAndNodup fs #[kName, kLevelParams, kType, kKind] then
        { st with status := arenaReject }
      else match jObjGet? fs kName, jObjGet? fs kLevelParams, jObjGet? fs kType, jObjGet? fs kKind with
      | some (.jNat nmExt), some (.jArr lpsArr), some (.jNat tyExt), some (.jStr kindBs) =>
        match parseQuotKind kindBs with
        | none => { st with status := arenaReject }
        | some qk =>
          let nmSl := st.names.idMap.getSlot nmExt
          let tySl := st.proofTbl.idMap.getSlot tyExt
          let (okL, lps) := extractNameSlotArrLoop st.names lpsArr lpsArr.size 0 (emptyU32 lpsArr.size)
          if nmSl == notFound32 || tySl == notFound32 || !okL || !u32ArrNodupLoop lps lps.size 0 then
            { st with status := arenaReject }
          else if syntaxOnly then st
          else
            let key := st.names.keyOfSlot nmSl.toNat
            let lpNums := mkSeqU32Loop lps.size 0 (emptyU32 lps.size)
            let lpList := u32ArrToNatListLoop lpNums lpNums.size 0 []
            let (stT, tyE, _) := matExportExprToEH st.names st.levels st.proofTbl lps lpNums st.inertDeclMask tySl.toNat
            if stT == arenaReject then { st with status := arenaReject }
            else if stT == arenaDecline then markPhaseADeclined st
            else
              let cv : ConstantVal .anon := ⟨key, lpList, tyE⟩
              if !quotPinHitFO qk cv then { st with status := arenaReject }
              else match qk with
                | .type =>
                  if !hOptIsEqA (st.nativeCtx.indexedFind? st.nativeLimit eqName) then
                    markPhaseADeclined st
                  else
                    let st0N : CachedCheckState .anon :=
                      ⟨st.nativeCtx, st.nativeLimit, Env.empty, st.nativeTrie,
                       st.nativeCache, st.nativeLC, st.nativeUC, DualArena.ofEmpty 32⟩
                    match seqInstallBasis st0N .quotK with
                    | .error _ => { st with status := arenaReject }
                    | .ok st1N =>
                      let ng := st.names.nsGroup.getD nmSl.toNat 1
                      let st' := { st with
                        nativeCtx   := st1N.ctx
                        nativeLimit := st1N.limit
                        nativeTrie  := st1N.indTrie
                        nativeCache := st1N.cache
                        nativeLC    := st1N.lc
                        nativeUC    := st1N.uc }
                      mirrorNativeConstList st' BasisKind.quotK.declsA st.declSeq ng
                | .ctor | .lift | .ind | .sound => st
      | _, _, _, _ => { st with status := arenaReject }
    else if eqBytesArr tag kInductive then
      if !jObjKeysAllowedAndNodup fs #[kTypes, kCtors, kRecs, kAll, kIsUnsafe] then
        { st with status := arenaReject }
      else match jObjGet? fs kTypes, jObjGet? fs kCtors, jObjGet? fs kRecs with
      | some (.jArr tys), some (.jArr ctors), some (.jArr recs) =>
        processExportInductive st tys ctors recs syntaxOnly
      | _, _, _ => { st with status := arenaReject }
    else { st with status := arenaReject }
  | _ => { st with status := arenaReject }

/-! ## Line Processing Loop & Top-Level Loader + Lazy Phase-B Proof Decoders -/

/-- Process one NDJSON line `bs[lineStart .. lineEnd)`: rejects blank lines (`blank_line_*`),
tries the zero-alloc canonical byte-template fast path, falling back to `parseJsonLineExact`. -/
def processExportLine (st : ExportLoadState) (bs : Array UInt8) (lineStart lineEnd : Nat) :
    ExportLoadState :=
  if st.status != arenaAccept then st
  else
    let s := skipWs bs lineEnd lineStart
    if Nat.ble lineEnd s then { st with status := arenaReject }
    else if st.hasMeta then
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
                  else processExportDecl st tag body st.phaseADeclined
                else { st with status := arenaReject }
              | _ => { st with status := arenaReject }
    else
      -- First line MUST be `meta`!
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
Returns `ExportLoadState` with `status ∈ {0=ACCEPT, 1=REJECT, 2=DECLINE}`,
verified `nativeCtx`/`nativeTrie`, and stream-ordered `env.tasks` (monotone `declSeq`
guarantees exact first-failure verdicts and zero `CheckCache` limit-regression resets!). -/
def loadExportBytes (bs : Array UInt8) (allowAxioms : Bool := false) : ExportLoadState :=
  if Nat.beq bs.size 0 then { allowAxioms, status := arenaAccept }
  else
    let st0 : ExportLoadState := { allowAxioms }
    let st1 := loadExportLinesLoop bs bs.size (bs.size + 1) 0 st0
    if st1.status != arenaAccept then st1
    else if !st1.hasMeta then { st1 with status := arenaReject }
    else if st1.phaseADeclined then
      if Nat.beq st1.env.tasks.size 0 then
        { st1 with status := arenaDecline }
      else
        -- Keep stream order & append final sentinel task so earlier Phase-B tasks run first!
        let tasks' := st1.env.tasks.pushTask 0 st1.declSeq st1.curCaps taskFlagPhaseADecline 0 0
        let permId := mkSeqU32Loop tasks'.size 0 (emptyU32 tasks'.size)
        { st1 with env := { st1.env with tasks := tasks' }, perm := permId }
    else
      -- Keep exact monotone `declSeq` stream order: 100% warm `CheckCache` reuse across
      -- Phase-B tasks and exact Arena first-failure semantics (`0` vs `1` vs `2`).
      let permId := mkSeqU32Loop st1.env.tasks.size 0 (emptyU32 st1.env.tasks.size)
      { st1 with perm := permId }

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
    let memo0 := EpochMap32.empty 256 8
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

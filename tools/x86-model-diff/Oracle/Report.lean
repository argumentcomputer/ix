/-! # Typed Lean & Canonical `IxON` (`[0xE9, 0x0F, 0x00, 0x06]`) Differential Oracle Report

Self-contained zero-TCB report schema for `tools/x86-model-diff`. Uses typed Lean
structures and canonical binary `IxON` (`E9 0F` `ToolReport` slot with `IxVersion`
`[0x00, 0x06]`) with exact trailing-byte rejection and round-trip verification.
Human-readable text is a pure formatter over `DiffReport`. ZERO JSON. -/

namespace X86ModelDiff

def ixonHeader : List UInt8 := [0xE9, 0x0F, 0x00, 0x06]
/-- Matches `Ix.Diagnostics.ToolReportKind.x86ModelDiffReport` (`0x01`). -/
def reportKindTag : UInt8 := 0x01
def maxFieldBytes : Nat := 4096

inductive RowStatus where
  | matchExact
  | matchRefined
  | valueMismatch
  | flagMismatch
  | faultMismatch
  | decodeMismatch
  | encodeMismatch
  | oracleStuck
  | oracleUnsupported
  deriving BEq, DecidableEq, Repr, Inhabited

def RowStatus.toTag : RowStatus → UInt8
  | .matchExact => 0
  | .matchRefined => 1
  | .valueMismatch => 2
  | .flagMismatch => 3
  | .faultMismatch => 4
  | .decodeMismatch => 5
  | .encodeMismatch => 6
  | .oracleStuck => 7
  | .oracleUnsupported => 8

def RowStatus.ofTag : UInt8 → Except String RowStatus
  | 0 => .ok .matchExact
  | 1 => .ok .matchRefined
  | 2 => .ok .valueMismatch
  | 3 => .ok .flagMismatch
  | 4 => .ok .faultMismatch
  | 5 => .ok .decodeMismatch
  | 6 => .ok .encodeMismatch
  | 7 => .ok .oracleStuck
  | 8 => .ok .oracleUnsupported
  | b => .error s!"invalid RowStatus tag: {b}"

def RowStatus.label : RowStatus → String
  | .matchExact => "exact"
  | .matchRefined => "refined"
  | .valueMismatch => "value-mismatch"
  | .flagMismatch => "flag-mismatch"
  | .faultMismatch => "fault-mismatch"
  | .decodeMismatch => "decode-mismatch"
  | .encodeMismatch => "encode-mismatch"
  | .oracleStuck => "oracle-stuck"
  | .oracleUnsupported => "oracle-unsupported"

structure CappedText where
  text : String
  abridged : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

def CappedText.mkCap (s : String) (cap : Nat := maxFieldBytes) : CappedText :=
  let bytes := s.toUTF8
  if bytes.size ≤ cap then
    { text := s, abridged := false }
  else
    let rec takeValid (n : Nat) : String :=
      match n with
      | 0 => ""
      | k + 1 =>
        let slice := bytes.extract 0 k
        match String.fromUTF8? slice with
        | some str => str
        | none => takeValid k
    { text := takeValid (cap + 1), abridged := true }

structure Discrepancy where
  kind : String
  caseLabel : String
  bytesHex : String
  expected : CappedText
  actual : CappedText
  deriving BEq, DecidableEq, Repr, Inhabited

structure RowResult where
  rowIndex : Nat
  mnemonic : String
  width : String
  form : String
  src : String
  isaTier : String
  isUnmappedSail : Bool
  casesRun : Nat
  encodeOk : Bool
  ixccDecodeOk : Bool
  oracleDecodeOk : Bool
  oracleReencodeOk : Bool
  status : RowStatus
  discrepancies : Array Discrepancy
  deriving BEq, DecidableEq, Repr, Inhabited

structure DiffReport where
  totalRows : Nat
  unmappedSailRows : Nat
  exactRows : Nat
  refinedRows : Nat
  valueMismatchRows : Nat
  flagMismatchRows : Nat
  faultMismatchRows : Nat
  decodeMismatchRows : Nat
  encodeMismatchRows : Nat
  oracleStuckRows : Nat
  oracleUnsupportedRows : Nat
  rows : Array RowResult
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Codec

private abbrev PutM := StateM ByteArray
private structure Cursor where
  bytes : ByteArray
  idx : Nat := 0
private abbrev GetM := EStateM String Cursor

private def putU8 (b : UInt8) : PutM Unit := modify (·.push b)

private def putBool (b : Bool) : PutM Unit := putU8 (if b then 1 else 0)

private def putU32LE (v : UInt32) : PutM Unit := do
  putU8 v.toUInt8
  putU8 (v >>> 8).toUInt8
  putU8 (v >>> 16).toUInt8
  putU8 (v >>> 24).toUInt8

private def putNatU32 (n : Nat) : PutM Unit := putU32LE (UInt32.ofNat n)

private def putBytes (ba : ByteArray) : PutM Unit := modify (·.append ba)

private def putString (s : String) : PutM Unit := do
  let bs := s.toUTF8
  putNatU32 bs.size
  putBytes bs

private def putCapped (c : CappedText) : PutM Unit := do
  putBool c.abridged
  putString c.text

private def putDiscrepancy (d : Discrepancy) : PutM Unit := do
  putString d.kind
  putString d.caseLabel
  putString d.bytesHex
  putCapped d.expected
  putCapped d.actual

private def putRow (r : RowResult) : PutM Unit := do
  putNatU32 r.rowIndex
  putString r.mnemonic
  putString r.width
  putString r.form
  putString r.src
  putString r.isaTier
  putBool r.isUnmappedSail
  putNatU32 r.casesRun
  putBool r.encodeOk
  putBool r.ixccDecodeOk
  putBool r.oracleDecodeOk
  putBool r.oracleReencodeOk
  putU8 r.status.toTag
  putNatU32 r.discrepancies.size
  for d in r.discrepancies do
    putDiscrepancy d

private def getU8 : GetM UInt8 := do
  let c ← get
  if h : c.idx < c.bytes.size then
    set { c with idx := c.idx + 1 }
    return c.bytes[c.idx]'h
  else
    throw "EOF"

private def getBool : GetM Bool := do
  match ← getU8 with
  | 0 => return false
  | 1 => return true
  | b => throw s!"expected Bool (0/1), got {b}"

private def getU32LE : GetM UInt32 := do
  let b0 ← getU8
  let b1 ← getU8
  let b2 ← getU8
  let b3 ← getU8
  return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

private def getNatU32 : GetM Nat := return (← getU32LE).toNat

private def getBytes (n : Nat) : GetM ByteArray := do
  let c ← get
  if c.idx + n ≤ c.bytes.size then
    let chunk := c.bytes.extract c.idx (c.idx + n)
    set { c with idx := c.idx + n }
    return chunk
  else
    throw s!"EOF: need {n} bytes at {c.idx}, size {c.bytes.size}"

private def getString : GetM String := do
  let len ← getNatU32
  let bs ← getBytes len
  match String.fromUTF8? bs with
  | some s => return s
  | none => throw "invalid UTF-8 string"

private def getCapped : GetM CappedText := do
  let abridged ← getBool
  let text ← getString
  return { text, abridged }

private def getDiscrepancy : GetM Discrepancy := do
  let kind ← getString
  let caseLabel ← getString
  let bytesHex ← getString
  let expected ← getCapped
  let actual ← getCapped
  return { kind, caseLabel, bytesHex, expected, actual }

private def getRow : GetM RowResult := do
  let rowIndex ← getNatU32
  let mnemonic ← getString
  let width ← getString
  let form ← getString
  let src ← getString
  let isaTier ← getString
  let isUnmappedSail ← getBool
  let casesRun ← getNatU32
  let encodeOk ← getBool
  let ixccDecodeOk ← getBool
  let oracleDecodeOk ← getBool
  let oracleReencodeOk ← getBool
  let statusByte ← getU8
  let status ← match RowStatus.ofTag statusByte with
    | .ok s => pure s
    | .error e => throw e
  let discCount ← getNatU32
  let mut discrepancies := Array.mkEmpty discCount
  for _ in [0:discCount] do
    discrepancies := discrepancies.push (← getDiscrepancy)
  return {
    rowIndex, mnemonic, width, form, src, isaTier, isUnmappedSail,
    casesRun, encodeOk, ixccDecodeOk, oracleDecodeOk, oracleReencodeOk,
    status, discrepancies
  }

def encodeReport (r : DiffReport) : ByteArray :=
  let action : PutM Unit := do
    for b in ixonHeader do putU8 b
    putU8 reportKindTag
    putNatU32 r.totalRows
    putNatU32 r.unmappedSailRows
    putNatU32 r.exactRows
    putNatU32 r.refinedRows
    putNatU32 r.valueMismatchRows
    putNatU32 r.flagMismatchRows
    putNatU32 r.faultMismatchRows
    putNatU32 r.decodeMismatchRows
    putNatU32 r.encodeMismatchRows
    putNatU32 r.oracleStuckRows
    putNatU32 r.oracleUnsupportedRows
    putNatU32 r.rows.size
    for row in r.rows do
      putRow row
  (action.run ByteArray.empty).2

def decodeReport (bytes : ByteArray) : Except String DiffReport :=
  let action : GetM DiffReport := do
    let h0 ← getU8
    let h1 ← getU8
    let h2 ← getU8
    let h3 ← getU8
    unless [h0, h1, h2, h3] == ixonHeader do
      throw s!"bad IxON header: expected E9 0F 00 06, got {[h0, h1, h2, h3]}"
    let kind ← getU8
    unless kind == reportKindTag do
      throw s!"bad report kind tag: expected {reportKindTag}, got {kind}"
    let totalRows ← getNatU32
    let unmappedSailRows ← getNatU32
    let exactRows ← getNatU32
    let refinedRows ← getNatU32
    let valueMismatchRows ← getNatU32
    let flagMismatchRows ← getNatU32
    let faultMismatchRows ← getNatU32
    let decodeMismatchRows ← getNatU32
    let encodeMismatchRows ← getNatU32
    let oracleStuckRows ← getNatU32
    let oracleUnsupportedRows ← getNatU32
    let rowCount ← getNatU32
    let mut rows := Array.mkEmpty rowCount
    for _ in [0:rowCount] do
      rows := rows.push (← getRow)
    return {
      totalRows, unmappedSailRows, exactRows, refinedRows,
      valueMismatchRows, flagMismatchRows, faultMismatchRows,
      decodeMismatchRows, encodeMismatchRows, oracleStuckRows,
      oracleUnsupportedRows, rows
    }
  match action.run { bytes, idx := 0 } with
  | .error e _ => .error e
  | .ok r cursor =>
    if cursor.idx == bytes.size then .ok r
    else .error s!"trailing bytes: consumed {cursor.idx} of {bytes.size}"

/-- Verify canonical `IxON` round-trip and negative rejection controls. -/
def selfTest (r : DiffReport) : Except String Unit := do
  let encoded := encodeReport r
  match decodeReport encoded with
  | .error e => throw s!"round-trip decode failed: {e}"
  | .ok r' =>
    unless r' == r do throw "round-trip mismatch"
  -- Negative control 1: bad version byte
  let badVer := encoded.set! 2 0x02
  if (decodeReport badVer).isOk then
    throw "negative control failed: accepted version 0x02"
  -- Negative control 2: trailing byte
  let trailing := encoded.push 0x00
  if (decodeReport trailing).isOk then
    throw "negative control failed: accepted trailing byte"
  -- Negative control 3: truncated buffer
  if (decodeReport (encoded.extract 0 3)).isOk then
    throw "negative control failed: accepted truncated header"
  -- Negative control 4: wrong tag bank
  let badTag := encoded.set! 0 0xE8
  if (decodeReport badTag).isOk then
    throw "negative control failed: accepted tag 0xE8"
  -- Negative control 5: cross-variant byte-4 ToolReportKind tags (incl. legacy 0x4D / 0x52)
  for badKind in ([0x00, 0x02, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8) do
    if (decodeReport (encoded.set! 4 badKind)).isOk then
      throw s!"negative control failed: accepted ToolReportKind {badKind}"
  return ()

end Codec

def renderText (r : DiffReport) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push "=== x86-model Differential Oracle Report (IxON E9 0F 00 06) ==="
  let unmapExact := (r.rows.filter (fun row => row.isUnmappedSail && row.status == .matchExact)).size
  lines := lines.push s!"total_rows:             {r.totalRows}"
  lines := lines.push s!"unmapped_sail_rows:     {r.unmappedSailRows} (exact={unmapExact}/{r.unmappedSailRows})"
  lines := lines.push s!"exact:                  {r.exactRows}"
  lines := lines.push s!"refined:                {r.refinedRows}"
  lines := lines.push s!"value_mismatch:         {r.valueMismatchRows}"
  lines := lines.push s!"flag_mismatch:          {r.flagMismatchRows}"
  lines := lines.push s!"fault_mismatch:         {r.faultMismatchRows}"
  lines := lines.push s!"decode_mismatch:        {r.decodeMismatchRows}"
  lines := lines.push s!"encode_mismatch:        {r.encodeMismatchRows}"
  lines := lines.push s!"oracle_stuck:           {r.oracleStuckRows}"
  lines := lines.push s!"oracle_unsupported:     {r.oracleUnsupportedRows}"
  lines := lines.push ""
  lines := lines.push "--- 57 Unmapped Sail-x86 Rows ---"
  for row in r.rows do
    if row.isUnmappedSail then
      lines := lines.push s!"[{row.rowIndex}] {row.mnemonic} {row.width} {row.form} src={row.src} tier={row.isaTier} cases={row.casesRun} enc={row.encodeOk} ixDec={row.ixccDecodeOk} oraDec={row.oracleDecodeOk} oraEnc={row.oracleReencodeOk} status={row.status.label} diffs={row.discrepancies.size}"
  lines := lines.push ""
  lines := lines.push "--- Discrepancies (All 345 Rows) ---"
  let mut anyDiff := false
  for row in r.rows do
    if !row.discrepancies.isEmpty then
      anyDiff := true
      let unmapTag := if row.isUnmappedSail then " [UNMAPPED-SAIL]" else ""
      lines := lines.push s!"ROW [{row.rowIndex}] {row.mnemonic} {row.width} {row.form} src={row.src} tier={row.isaTier} status={row.status.label}{unmapTag}:"
      for d in row.discrepancies do
        let abr := if d.expected.abridged || d.actual.abridged then " [abridged]" else ""
        lines := lines.push s!"  - {d.kind} ({d.caseLabel}) bytes=[{d.bytesHex}]{abr}"
        lines := lines.push s!"      ixcc:   {d.expected.text}"
        lines := lines.push s!"      oracle: {d.actual.text}"
  if !anyDiff then
    lines := lines.push "(none)"
  return "\n".intercalate lines.toList

end X86ModelDiff

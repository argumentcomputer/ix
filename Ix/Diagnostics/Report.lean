module

public import Ix.Version
meta import Ix.Version

/-! # Typed Diagnostics & Canonical `IxON` `ToolReport` (`Ix.Diagnostics.Report`)

Typed Lean report and diagnostic structures with a canonical `IxON` binary codec
using container tag `0xE9 0x0F` (`ToolReport`) and `IxVersion = Ix.IxVersion.current` (`[0x00, 0x06]`).

Design invariants (no JSON anywhere in this module):
- Lean structs (`VerifyReport`, `Diagnostic`) are the single source of truth.
- Generation-time UTF-8-safe byte caps (`SHOWN_CAP = 4096`, `GOAL_CAP = 65536`)
  bound every emitted diagnostic string and statement payload, setting
  `abridged := true` whenever truncation occurs.
- Binary decoding rejects truncated inputs, invalid UTF-8, unknown enum tags,
  wrong magic/version headers, oversized arrays or fields, and trailing bytes.
- Human-readable text is a pure formatter over `VerifyReport` (`formatText`).
- Lightweight (only `Ix.Version`) so compile-time `#guard` checks run cleanly.
-/

public section

namespace Ix.Diagnostics

/-! ## Minimal Pure Binary Codec Helpers (Matching `IxCK.Ixon.Codec` Wire Semantics) -/

private abbrev PutM := StateM ByteArray

private structure GetState where
  idx : Nat := 0
  bytes : ByteArray := .empty

private abbrev GetM := EStateM String GetState

private def runPut (p : PutM Unit) : ByteArray := (p.run ByteArray.empty).2

private def runGetExact (getm : GetM α) (bytes : ByteArray) : Except String α :=
  match getm.run { idx := 0, bytes } with
  | .ok a state =>
    if state.idx = bytes.size then .ok a
    else .error s!"trailing bytes: consumed {state.idx} of {bytes.size}"
  | .error e _ => .error e

private def putU8 (x : UInt8) : PutM Unit :=
  StateT.modifyGet (fun s => ((), s.push x))

private def getU8 : GetM UInt8 := do
  let st ← get
  if st.idx < st.bytes.size then
    let b := st.bytes[st.idx]!
    set { st with idx := st.idx + 1 }
    return b
  else
    throw "EOF"

private def putBytes (x : ByteArray) : PutM Unit :=
  StateT.modifyGet (fun s => ((), s.append x))

private def getBytes (len : Nat) : GetM ByteArray := do
  let st ← get
  if st.idx + len <= st.bytes.size then
    let chunk := st.bytes.extract st.idx (st.idx + len)
    set { st with idx := st.idx + len }
    return chunk
  else
    throw s!"EOF: need {len} bytes at index {st.idx}, but size is {st.bytes.size}"

/-- Canonical 4-byte `IxON` header for `ToolReport` (`0xE9 0x0F` + `IxVersion.current`). -/
def toolReportHeader : ByteArray :=
  ⟨#[0xE9, 0x0F, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]⟩

/-- Generation-time byte cap for shown diagnostic fields (`tool`, `target`, `subject`,
`message`, `hint`, `claimDigestHex`). -/
def SHOWN_CAP : Nat := 4096

/-- Generation-time byte cap for statement / goal payloads. -/
def GOAL_CAP : Nat := 65536

/-- Safety ceiling on the number of diagnostics carried in one report. -/
def maxDiagnostics : Nat := 4096

/-- Check whether `b` begins with the canonical `[0xE9, 0x0F, 0x00, 0x06]` header (`IxVersion.current`). -/
def isToolReportHeader (b : ByteArray) : Bool :=
  b.size ≥ 4 &&
  b[0]! == 0xE9 && b[1]! == 0x0F &&
  b[2]! == Ix.IxVersion.current.major && b[3]! == Ix.IxVersion.current.minor

/-- Whether `b` is a UTF-8 continuation byte (`10xxxxxx`). -/
private def isUtf8Cont (b : UInt8) : Bool :=
  (b &&& 0xC0) == 0x80

/-- Walk `pos` backward until it lies on a UTF-8 code-point boundary within `bytes`. -/
private def backToUtf8Boundary (bytes : ByteArray) : Nat → Nat
  | 0 => 0
  | pos + 1 =>
    if h : pos + 1 < bytes.size then
      if isUtf8Cont bytes[pos + 1] then backToUtf8Boundary bytes pos else pos + 1
    else
      backToUtf8Boundary bytes pos

/-- Truncate `s` at a UTF-8 code-point boundary so its UTF-8 encoding is at most `cap` bytes.
Returns `(result, wasAbridged)`. -/
def truncateUtf8Bytes (s : String) (cap : Nat) : String × Bool :=
  let bytes := s.toByteArray
  if bytes.size ≤ cap then
    (s, false)
  else
    let cut := backToUtf8Boundary bytes cap
    let rec fit : Nat → String
      | 0 => ""
      | n + 1 =>
        let slice := bytes.extract 0 (n + 1)
        if hv : slice.IsValidUTF8 then String.fromUTF8 slice hv else fit n
    (fit cut, true)

/-- Bounded UTF-8 truncation always respects the byte cap. -/
theorem truncateUtf8Bytes_size_le (s : String) (cap : Nat) :
    (truncateUtf8Bytes s cap).1.toUTF8.size ≤ cap := by
  unfold truncateUtf8Bytes
  by_cases h : s.toByteArray.size ≤ cap
  · simp only [h, ↓reduceIte, String.toUTF8_eq_toByteArray]
  · simp only [h, ↓reduceIte]
    have hcut_le : backToUtf8Boundary s.toByteArray cap ≤ cap := by
      have aux : ∀ n, backToUtf8Boundary s.toByteArray n ≤ n := by
        intro n
        induction n with
        | zero => simp [backToUtf8Boundary]
        | succ k ih =>
          unfold backToUtf8Boundary
          split
          · split
            · exact Nat.le_trans ih (Nat.le_succ k)
            · exact Nat.le_refl _
          · exact Nat.le_trans ih (Nat.le_succ k)
      exact aux cap
    suffices ∀ n, n ≤ cap →
        (truncateUtf8Bytes.fit s.toByteArray n).toUTF8.size ≤ cap by
      exact this (backToUtf8Boundary s.toByteArray cap) hcut_le
    intro n hn
    induction n with
    | zero =>
      simp [truncateUtf8Bytes.fit]
    | succ k ih =>
      unfold truncateUtf8Bytes.fit
      dsimp only
      split
      · rw [String.toUTF8_eq_toByteArray]
        change (s.toByteArray.extract 0 (k + 1)).size ≤ cap
        rw [ByteArray.size_extract]
        omega
      · exact ih (Nat.le_trans (Nat.le_succ k) hn)

/-- Truncation is the identity when `s` already fits within `cap` UTF-8 bytes. -/
theorem truncateUtf8Bytes_of_le (s : String) (cap : Nat) (h : s.toUTF8.size ≤ cap) :
    truncateUtf8Bytes s cap = (s, false) := by
  have h' : s.toByteArray.size ≤ cap := by simpa [String.toUTF8_eq_toByteArray] using h
  simp only [truncateUtf8Bytes, h', ↓reduceIte]

/-- Truncate an optional string at `cap` UTF-8 bytes, returning `(opt, wasAbridged)`. -/
def truncateOptUtf8Bytes (s? : Option String) (cap : Nat) : Option String × Bool :=
  match s? with
  | none => (none, false)
  | some s =>
    let (t, ab) := truncateUtf8Bytes s cap
    (some t, ab)

/-! ## Typed Diagnostic & Report Structures -/

/-- Mandatory byte-4 discriminator inside `ToolReport` (`[0xE9, 0x0F, 0x00, 0x06, kind]`).
Eliminates the 6-way byte-4 collision between `VerifyReport`, `x86-model-diff`,
`ix catalog` FFI reports, `ix margin` export tables, and `ixcc --ixon` reports.
CLI input `RevealConstantInfo` (`0x52` / `'R'`) is moved out of `0xE9 0F` into
canonical `0xE6` `revealClaim` preimage framing (`[0xE6, 0x00, 0x06, 0x52]`). -/
inductive ToolReportKind where
  | verifyReport        -- 0x00: `Ix.Diagnostics.VerifyReport`
  | x86ModelDiffReport  -- 0x01: `X86ModelDiff.DiffReport`
  | catalogReport       -- 0x02: `ix catalog` / `ix env merge` response (`+ subMsg`)
  | marginReport        -- 0x03: `ix margin` export table (`MarginTable`)
  | ixccCompileReport   -- 0x04: `ixcc --ixon` compile/check/verify report
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Wire byte-4 tag for `ToolReportKind`. -/
@[expose] def ToolReportKind.toTag : ToolReportKind → UInt8
  | .verifyReport => 0x00
  | .x86ModelDiffReport => 0x01
  | .catalogReport => 0x02
  | .marginReport => 0x03
  | .ixccCompileReport => 0x04

/-- Decode `ToolReportKind` from wire byte 4 (fail-closed on legacy `0x4D`, `0x52`, etc.). -/
@[expose] def ToolReportKind.ofTag? : UInt8 → Option ToolReportKind
  | 0x00 => some .verifyReport
  | 0x01 => some .x86ModelDiffReport
  | 0x02 => some .catalogReport
  | 0x03 => some .marginReport
  | 0x04 => some .ixccCompileReport
  | _ => none

theorem ToolReportKind.ofTag?_toTag (k : ToolReportKind) :
    ToolReportKind.ofTag? k.toTag = some k := by
  cases k <;> rfl

theorem ToolReportKind.toTag_verifyReport : ToolReportKind.verifyReport.toTag = 0x00 := rfl
theorem ToolReportKind.toTag_x86ModelDiffReport : ToolReportKind.x86ModelDiffReport.toTag = 0x01 := rfl
theorem ToolReportKind.toTag_catalogReport : ToolReportKind.catalogReport.toTag = 0x02 := rfl
theorem ToolReportKind.toTag_marginReport : ToolReportKind.marginReport.toTag = 0x03 := rfl
theorem ToolReportKind.toTag_ixccCompileReport : ToolReportKind.ixccCompileReport.toTag = 0x04 := rfl

/-- Canonical 5-byte `IxON` header for a specific `ToolReportKind`. -/
def ToolReportKind.header (k : ToolReportKind) : ByteArray :=
  toolReportHeader.push k.toTag

/-- Inspect the mandatory byte-4 `ToolReportKind` of a `[0xE9, 0x0F, 0x00, 0x06, ...]` buffer. -/
def peekToolReportKind? (b : ByteArray) : Option ToolReportKind :=
  if isToolReportHeader b && b.size ≥ 5 then ToolReportKind.ofTag? b[4]! else none

/-- Canonical 4-byte `IxON` header for `BenchReport` (`0xE9 0x10` + `IxVersion.current`). -/
def benchReportHeader : ByteArray :=
  ⟨#[0xE9, 0x10, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]⟩

/-- Mandatory byte-4 discriminator inside `BenchReport` (`[0xE9, 0x10, 0x00, 0x06, kind]`).
Unifies `Ix` benchmark tables, `IxCCTests.Prover.BenchAndCt` fixed micro-bench reports,
and `w2h2` GMP comparison reports under one non-colliding `E9 10` schema. -/
inductive BenchReportKind where
  | criterionTable     -- 0x00: `Ix.Benchmark` table/row schema (reserved for binary codec)
  | cryptoMicroBench   -- 0x01: 102-byte `BLAKE2b-512` / `arrays_crypto` micro-bench report
  | w2h2GmpComparison  -- 0x02: variable-length `w2h2-ixcc-gmp` comparison report
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Wire byte-4 tag for `BenchReportKind`. -/
@[expose] def BenchReportKind.toTag : BenchReportKind → UInt8
  | .criterionTable => 0x00
  | .cryptoMicroBench => 0x01
  | .w2h2GmpComparison => 0x02

/-- Decode `BenchReportKind` from wire byte 4 (rejects legacy untagged `0x04` and `0x0D`). -/
@[expose] def BenchReportKind.ofTag? : UInt8 → Option BenchReportKind
  | 0x00 => some .criterionTable
  | 0x01 => some .cryptoMicroBench
  | 0x02 => some .w2h2GmpComparison
  | _ => none

theorem BenchReportKind.ofTag?_toTag (k : BenchReportKind) :
    BenchReportKind.ofTag? k.toTag = some k := by
  cases k <;> rfl

/-- Canonical 5-byte `IxON` header for a specific `BenchReportKind`. -/
def BenchReportKind.header (k : BenchReportKind) : ByteArray :=
  benchReportHeader.push k.toTag

/-- Canonical `E9 10 00 06 01` micro-bench report matching
`IxCCTests.Prover.BenchAndCt.BenchReport` byte-for-byte (102 bytes total). -/
structure CryptoMicroBenchReport where
  mode : UInt8
  iters : UInt64
  totalBytes : UInt64
  elapsedNs : UInt64
  mibPerSec : UInt64
  checksum : ByteArray
  deriving BEq, DecidableEq, Inhabited

instance : Repr CryptoMicroBenchReport where
  reprPrec r _ :=
    Std.Format.text
      s!"\{ mode := {r.mode}, iters := {r.iters}, totalBytes := {r.totalBytes}, elapsedNs := {r.elapsedNs}, mibPerSec := {r.mibPerSec}, checksumBytes := {r.checksum.size} }"

/-- Severity level of a structured diagnostic entry. -/
inductive Severity where
  | info
  | warning
  | error
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Wire tag for `Severity`. -/
def Severity.toTag : Severity → UInt8
  | .info => 0
  | .warning => 1
  | .error => 2

/-- Decode `Severity` from wire tag. -/
def Severity.ofTag? : UInt8 → Option Severity
  | 0 => some .info
  | 1 => some .warning
  | 2 => some .error
  | _ => none

theorem Severity.ofTag?_toTag (s : Severity) : Severity.ofTag? s.toTag = some s := by
  cases s <;> rfl

/-- Overall verification outcome. -/
inductive VerifyOutcome where
  | accepted
  | rejected
  | partialOk
  | usageError
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Wire tag for `VerifyOutcome`. -/
def VerifyOutcome.toTag : VerifyOutcome → UInt8
  | .accepted => 0
  | .rejected => 1
  | .partialOk => 2
  | .usageError => 3

/-- Decode `VerifyOutcome` from wire tag. -/
def VerifyOutcome.ofTag? : UInt8 → Option VerifyOutcome
  | 0 => some .accepted
  | 1 => some .rejected
  | 2 => some .partialOk
  | 3 => some .usageError
  | _ => none

theorem VerifyOutcome.ofTag?_toTag (o : VerifyOutcome) :
    VerifyOutcome.ofTag? o.toTag = some o := by
  cases o <;> rfl

/-- Stable display label for `VerifyOutcome`. -/
def VerifyOutcome.label : VerifyOutcome → String
  | .accepted => "accepted"
  | .rejected => "rejected"
  | .partialOk => "partial"
  | .usageError => "usage-error"

/-- Structured diagnostic code (wire tag: 16-bit LE integer). -/
inductive DiagnosticCode where
  | ok
  | usage
  | envOverrideRejected
  | pinMissingOrCorrupt
  | policyRefused
  | verifierRejected
  | verifierDisagreement
  | legacyRouteRefused
  | uncertifiedArtifact
  | devOnlyNotice
  | internalError
  | other (code : UInt16)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Wire code for `DiagnosticCode`. Values `0x0000..0x000A` are reserved for named codes. -/
def DiagnosticCode.toUInt16 : DiagnosticCode → UInt16
  | .ok => 0
  | .usage => 1
  | .envOverrideRejected => 2
  | .pinMissingOrCorrupt => 3
  | .policyRefused => 4
  | .verifierRejected => 5
  | .verifierDisagreement => 6
  | .legacyRouteRefused => 7
  | .uncertifiedArtifact => 8
  | .devOnlyNotice => 9
  | .internalError => 10
  | .other code => code

/-- Decode `DiagnosticCode` from its 16-bit wire code. -/
def DiagnosticCode.ofUInt16 (c : UInt16) : DiagnosticCode :=
  match c.toNat with
  | 0 => .ok
  | 1 => .usage
  | 2 => .envOverrideRejected
  | 3 => .pinMissingOrCorrupt
  | 4 => .policyRefused
  | 5 => .verifierRejected
  | 6 => .verifierDisagreement
  | 7 => .legacyRouteRefused
  | 8 => .uncertifiedArtifact
  | 9 => .devOnlyNotice
  | 10 => .internalError
  | _ => .other c

/-- Canonical display name for `DiagnosticCode`. -/
def DiagnosticCode.label : DiagnosticCode → String
  | .ok => "ok"
  | .usage => "usage"
  | .envOverrideRejected => "env-override-rejected"
  | .pinMissingOrCorrupt => "pin-missing-or-corrupt"
  | .policyRefused => "policy-refused"
  | .verifierRejected => "verifier-rejected"
  | .verifierDisagreement => "verifier-disagreement"
  | .legacyRouteRefused => "legacy-route-refused"
  | .uncertifiedArtifact => "uncertified-artifact"
  | .devOnlyNotice => "dev-only-notice"
  | .internalError => "internal-error"
  | .other c => s!"code-{c.toNat}"

/-- One bounded diagnostic entry inside a `VerifyReport`. -/
structure Diagnostic where
  severity : Severity
  code : DiagnosticCode
  subject : String
  message : String
  hint : Option String := none
  abridged : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Smart constructor enforcing `SHOWN_CAP` (4 KiB) at generation time on every string field
and recording `abridged = true` if any field was truncated. -/
def Diagnostic.mkCapped (severity : Severity) (code : DiagnosticCode)
    (subject message : String) (hint : Option String := none)
    (abridged : Bool := false) : Diagnostic :=
  let (subj, ab1) := truncateUtf8Bytes subject SHOWN_CAP
  let (msg, ab2) := truncateUtf8Bytes message SHOWN_CAP
  let (h, ab3) := truncateOptUtf8Bytes hint SHOWN_CAP
  { severity
    code
    subject := subj
    message := msg
    hint := h
    abridged := abridged || ab1 || ab2 || ab3 }

/-- Whether every field of `d` respects `SHOWN_CAP`. -/
def Diagnostic.isWithinCaps (d : Diagnostic) : Bool :=
  d.subject.toUTF8.size ≤ SHOWN_CAP &&
  d.message.toUTF8.size ≤ SHOWN_CAP &&
  (match d.hint with | none => true | some h => h.toUTF8.size ≤ SHOWN_CAP)

/-- Typed verification report emitted as canonical `IxON` (`0xE9 0x0F 0x00 0x06`) or
formatted into human-readable prose via `formatText`. -/
structure VerifyReport where
  outcome : VerifyOutcome
  exitCode : UInt8
  tool : String
  target : String
  claimDigestHex : Option String := none
  statement : String := ""
  diagnostics : Array Diagnostic := #[]
  abridged : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Smart constructor enforcing `SHOWN_CAP` (4 KiB) on metadata/diagnostic fields and
`GOAL_CAP` (64 KiB) on `statement`, capping `diagnostics.size` at `maxDiagnostics`, and
setting `abridged := true` whenever any truncation occurs. -/
def VerifyReport.mkCapped (outcome : VerifyOutcome) (exitCode : UInt8)
    (tool target : String) (claimDigestHex : Option String := none)
    (statement : String := "") (diagnostics : Array Diagnostic := #[])
    (abridged : Bool := false) : VerifyReport :=
  let (tool', ab1) := truncateUtf8Bytes tool SHOWN_CAP
  let (target', ab2) := truncateUtf8Bytes target SHOWN_CAP
  let (claim', ab3) := truncateOptUtf8Bytes claimDigestHex SHOWN_CAP
  let (stmt', ab4) := truncateUtf8Bytes statement GOAL_CAP
  let diagsTruncated := diagnostics.size > maxDiagnostics
  let cappedSlice := if diagsTruncated then diagnostics.extract 0 maxDiagnostics else diagnostics
  let cappedDiags := cappedSlice.map fun d =>
    Diagnostic.mkCapped d.severity d.code d.subject d.message d.hint d.abridged
  let anyDiagAbridged := cappedDiags.any (·.abridged)
  { outcome
    exitCode
    tool := tool'
    target := target'
    claimDigestHex := claim'
    statement := stmt'
    diagnostics := cappedDiags
    abridged := abridged || ab1 || ab2 || ab3 || ab4 || diagsTruncated || anyDiagAbridged }

/-- Normalize an existing `VerifyReport` so all generation-time caps hold and `abridged`
reflects any truncation. -/
def VerifyReport.normalize (r : VerifyReport) : VerifyReport :=
  VerifyReport.mkCapped r.outcome r.exitCode r.tool r.target
    r.claimDigestHex r.statement r.diagnostics r.abridged

/-- Whether all fields and diagnostic entries of `r` obey `SHOWN_CAP`, `GOAL_CAP`, and
`maxDiagnostics`. -/
def VerifyReport.isWithinCaps (r : VerifyReport) : Bool :=
  r.tool.toUTF8.size ≤ SHOWN_CAP &&
  r.target.toUTF8.size ≤ SHOWN_CAP &&
  (match r.claimDigestHex with | none => true | some c => c.toUTF8.size ≤ SHOWN_CAP) &&
  r.statement.toUTF8.size ≤ GOAL_CAP &&
  r.diagnostics.size ≤ maxDiagnostics &&
  r.diagnostics.all (·.isWithinCaps)

theorem Diagnostic.mkCapped_withinCaps (severity : Severity) (code : DiagnosticCode)
    (subject message : String) (hint : Option String) (abridged : Bool) :
    (Diagnostic.mkCapped severity code subject message hint abridged).isWithinCaps = true := by
  unfold Diagnostic.mkCapped Diagnostic.isWithinCaps
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨truncateUtf8Bytes_size_le subject SHOWN_CAP, truncateUtf8Bytes_size_le message SHOWN_CAP⟩, ?_⟩
  cases hint with
  | none => simp [truncateOptUtf8Bytes]
  | some h => simpa [truncateOptUtf8Bytes] using truncateUtf8Bytes_size_le h SHOWN_CAP

theorem VerifyReport.mkCapped_withinCaps (outcome : VerifyOutcome) (exitCode : UInt8)
    (tool target : String) (claimDigestHex : Option String)
    (statement : String) (diagnostics : Array Diagnostic) (abridged : Bool) :
    (VerifyReport.mkCapped outcome exitCode tool target claimDigestHex
      statement diagnostics abridged).isWithinCaps = true := by
  unfold VerifyReport.mkCapped VerifyReport.isWithinCaps
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨⟨⟨truncateUtf8Bytes_size_le tool SHOWN_CAP,
      truncateUtf8Bytes_size_le target SHOWN_CAP⟩, ?_⟩,
      truncateUtf8Bytes_size_le statement GOAL_CAP⟩, ?_⟩, ?_⟩
  · cases claimDigestHex with
    | none => simp [truncateOptUtf8Bytes]
    | some c => simpa [truncateOptUtf8Bytes] using truncateUtf8Bytes_size_le c SHOWN_CAP
  · split
    · simp [Array.size_map, Array.size_extract]; omega
    · rename_i h
      simp [Array.size_map]
      omega
  · intro i hi
    simp only [Array.getElem_map]
    exact Diagnostic.mkCapped_withinCaps _ _ _ _ _ _

/-! ## Canonical `IxON` `[0xE9, 0x0F, 0x00, 0x06]` Binary Codec -/

private def putU16LE (x : UInt16) : PutM Unit := do
  putU8 x.toUInt8
  putU8 (x >>> 8).toUInt8

private def getU16LE : GetM UInt16 := do
  let b0 ← getU8
  let b1 ← getU8
  return b0.toUInt16 ||| (b1.toUInt16 <<< 8)

private def putU32LE (x : UInt32) : PutM Unit := do
  putU8 x.toUInt8
  putU8 (x >>> 8).toUInt8
  putU8 (x >>> 16).toUInt8
  putU8 (x >>> 24).toUInt8

private def getU32LE : GetM UInt32 := do
  let b0 ← getU8
  let b1 ← getU8
  let b2 ← getU8
  let b3 ← getU8
  return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

private def putBool (b : Bool) : PutM Unit :=
  putU8 (if b then 1 else 0)

private def getBool : GetM Bool := do
  match ← getU8 with
  | 0 => return false
  | 1 => return true
  | other => throw s!"ToolReport: expected Bool byte (0 or 1), got {other}"

private def putStrCapped (s : String) (cap : Nat) : PutM Unit := do
  let bytes := s.toUTF8
  let bounded := if bytes.size ≤ cap then bytes else (truncateUtf8Bytes s cap).1.toUTF8
  putU32LE (UInt32.ofNat bounded.size)
  putBytes bounded

private def getStrCapped (label : String) (cap : Nat) : GetM String := do
  let len := (← getU32LE).toNat
  if len > cap then
    throw s!"ToolReport: field '{label}' length {len} exceeds cap {cap}"
  let bytes ← getBytes len
  match String.fromUTF8? bytes with
  | some s => return s
  | none => throw s!"ToolReport: field '{label}' contains invalid UTF-8"

private def putOptStrCapped (s? : Option String) (cap : Nat) : PutM Unit := do
  match s? with
  | none => putU8 0
  | some s =>
    putU8 1
    putStrCapped s cap

private def getOptStrCapped (label : String) (cap : Nat) : GetM (Option String) := do
  match ← getU8 with
  | 0 => return none
  | 1 => return some (← getStrCapped label cap)
  | other => throw s!"ToolReport: field '{label}' option tag must be 0 or 1, got {other}"

private def putDiagnostic (d : Diagnostic) : PutM Unit := do
  putU8 d.severity.toTag
  putU16LE d.code.toUInt16
  putStrCapped d.subject SHOWN_CAP
  putStrCapped d.message SHOWN_CAP
  putOptStrCapped d.hint SHOWN_CAP
  putBool d.abridged

private def getDiagnostic : GetM Diagnostic := do
  let sevTag ← getU8
  let some severity := Severity.ofTag? sevTag
    | throw s!"ToolReport: unknown Diagnostic severity tag {sevTag}"
  let code := DiagnosticCode.ofUInt16 (← getU16LE)
  let subject ← getStrCapped "diagnostic.subject" SHOWN_CAP
  let message ← getStrCapped "diagnostic.message" SHOWN_CAP
  let hint ← getOptStrCapped "diagnostic.hint" SHOWN_CAP
  let abridged ← getBool
  return { severity, code, subject, message, hint, abridged }

private def putReportBody (r : VerifyReport) : PutM Unit := do
  putBytes toolReportHeader
  putU8 ToolReportKind.verifyReport.toTag
  putU8 r.outcome.toTag
  putU8 r.exitCode
  putStrCapped r.tool SHOWN_CAP
  putStrCapped r.target SHOWN_CAP
  putOptStrCapped r.claimDigestHex SHOWN_CAP
  putStrCapped r.statement GOAL_CAP
  putBool r.abridged
  putU32LE (UInt32.ofNat r.diagnostics.size)
  for d in r.diagnostics do
    putDiagnostic d

private def getReportBody : GetM VerifyReport := do
  let hdr ← getBytes 4
  unless hdr == toolReportHeader do
    throw s!"ToolReport: invalid IxON header (expected E9 0F 00 06)"
  let kind ← getU8
  unless kind == ToolReportKind.verifyReport.toTag do
    throw s!"ToolReport: expected ToolReportKind.verifyReport (0x00), got {kind}"
  let outTag ← getU8
  let some outcome := VerifyOutcome.ofTag? outTag
    | throw s!"ToolReport: unknown VerifyOutcome tag {outTag}"
  let exitCode ← getU8
  let tool ← getStrCapped "tool" SHOWN_CAP
  let target ← getStrCapped "target" SHOWN_CAP
  let claimDigestHex ← getOptStrCapped "claimDigestHex" SHOWN_CAP
  let statement ← getStrCapped "statement" GOAL_CAP
  let abridged ← getBool
  let count := (← getU32LE).toNat
  if count > maxDiagnostics then
    throw s!"ToolReport: diagnostic count {count} exceeds cap {maxDiagnostics}"
  let mut diags : Array Diagnostic := Array.mkEmpty count
  for _ in [0:count] do
    diags := diags.push (← getDiagnostic)
  return { outcome, exitCode, tool, target, claimDigestHex, statement, diagnostics := diags, abridged }

/-- Encode `r` into canonical `IxON` `[0xE9, 0x0F, 0x00, 0x06]` bytes after enforcing all
generation-time byte caps (`SHOWN_CAP = 4096`, `GOAL_CAP = 65536`) and `abridged`. -/
def VerifyReport.encode (r : VerifyReport) : ByteArray :=
  runPut (putReportBody r.normalize)

/-- Encode `r` strictly without silently truncating: fails if any field exceeds its cap. -/
def VerifyReport.encodeChecked (r : VerifyReport) : Except String ByteArray :=
  if r.isWithinCaps then
    .ok (runPut (putReportBody r))
  else
    .error "ToolReport: report exceeds generation-time caps (SHOWN_CAP=4096 / GOAL_CAP=65536)"

/-- Decode a canonical `IxON` `[0xE9, 0x0F, 0x00, 0x06]` `VerifyReport`, rejecting malformed
headers, invalid UTF-8, unknown tags, oversized fields/arrays, and trailing bytes. -/
def VerifyReport.decode (bytes : ByteArray) : Except String VerifyReport :=
  runGetExact getReportBody bytes

/-! ## Canonical `E9 10 00 06 01` `CryptoMicroBenchReport` Codec -/

private def putU64LE (x : UInt64) : PutM Unit := do
  putU8 x.toUInt8
  putU8 (x >>> 8).toUInt8
  putU8 (x >>> 16).toUInt8
  putU8 (x >>> 24).toUInt8
  putU8 (x >>> 32).toUInt8
  putU8 (x >>> 40).toUInt8
  putU8 (x >>> 48).toUInt8
  putU8 (x >>> 56).toUInt8

private def getU64LE : GetM UInt64 := do
  let b0 ← getU8
  let b1 ← getU8
  let b2 ← getU8
  let b3 ← getU8
  let b4 ← getU8
  let b5 ← getU8
  let b6 ← getU8
  let b7 ← getU8
  return b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

/-- Encode a canonical 102-byte `E9 10 00 06 01` `CryptoMicroBenchReport`. -/
def CryptoMicroBenchReport.encode (r : CryptoMicroBenchReport) : Except String ByteArray :=
  if r.checksum.size != 64 then
    .error s!"BenchReport: expected 64-byte BLAKE2b-512 checksum, got {r.checksum.size}"
  else
    .ok <| runPut do
      putBytes benchReportHeader
      putU8 BenchReportKind.cryptoMicroBench.toTag
      putU8 r.mode
      putU64LE r.iters
      putU64LE r.totalBytes
      putU64LE r.elapsedNs
      putU64LE r.mibPerSec
      putBytes r.checksum

/-- Decode a canonical 102-byte `E9 10 00 06 01` `CryptoMicroBenchReport` fail-closed. -/
def CryptoMicroBenchReport.decode (bytes : ByteArray) : Except String CryptoMicroBenchReport :=
  runGetExact (do
    let hdr ← getBytes 4
    unless hdr == benchReportHeader do
      throw "BenchReport: invalid IxON header (expected E9 10 00 06)"
    let kind ← getU8
    unless kind == BenchReportKind.cryptoMicroBench.toTag do
      throw s!"BenchReport: expected BenchReportKind.cryptoMicroBench (0x01), got {kind}"
    let mode ← getU8
    let iters ← getU64LE
    let totalBytes ← getU64LE
    let elapsedNs ← getU64LE
    let mibPerSec ← getU64LE
    let checksum ← getBytes 64
    return { mode, iters, totalBytes, elapsedNs, mibPerSec, checksum }) bytes

/-! ## Pure Human-Text Formatter -/

private def severityLabel : Severity → String
  | .info => "info"
  | .warning => "warning"
  | .error => "error"

/-- Format a `VerifyReport` into human-readable text. Strictly downstream of the typed Lean
struct — no JSON involved. -/
def VerifyReport.formatText (r : VerifyReport) : String := Id.run do
  let mut lines : Array String := #[]
  let hdrSuffix := if r.abridged then " [abridged]" else ""
  let head := match r.claimDigestHex with
    | some hex =>
      s!"{r.tool}: {r.outcome.label} ({r.target}, claim {hex}){hdrSuffix}"
    | none =>
      if r.target.isEmpty then s!"{r.tool}: {r.outcome.label}{hdrSuffix}"
      else s!"{r.tool}: {r.outcome.label} ({r.target}){hdrSuffix}"
  lines := lines.push head
  if !r.statement.isEmpty then
    lines := lines.push r.statement
  for d in r.diagnostics do
    let ab := if d.abridged then " [abridged]" else ""
    let subj := if d.subject.isEmpty then "" else s!" {d.subject}:"
    lines := lines.push s!"  [{severityLabel d.severity}/{d.code.label}]{subj} {d.message}{ab}"
    if let some hint := d.hint then
      lines := lines.push s!"    hint: {hint}"
  return "\n".intercalate lines.toList

/-! ## Compile-Time Round-Trip & Cap Guards -/

private def sampleReport : VerifyReport :=
  VerifyReport.mkCapped .rejected 2 "ix verify" "proof.bin" (some "deadbeef")
    "theorem: none" #[
      Diagnostic.mkCapped .error .envOverrideRejected "IX_TILING2_OUTER_DIR"
        "forbidden env var set" (some "remove IX_TILING2_OUTER_DIR"),
      Diagnostic.mkCapped .warning .uncertifiedArtifact "custom.ixa"
        "development only" none
    ]

#guard toolReportHeader == ⟨#[0xE9, 0x0F, 0x00, 0x06]⟩
#guard benchReportHeader == ⟨#[0xE9, 0x10, 0x00, 0x06]⟩
#guard isToolReportHeader sampleReport.encode
#guard peekToolReportKind? sampleReport.encode == some .verifyReport
#guard match VerifyReport.decode sampleReport.encode with
  | .ok r => r == sampleReport
  | .error _ => false
#guard (VerifyReport.decode (sampleReport.encode.push 0x00)).isOk == false
#guard (VerifyReport.decode (⟨#[0xE9, 0x0E, 0x00, 0x06]⟩)).isOk == false
-- Cross-variant byte-4 negative guards: VerifyReport must reject every other ToolReportKind and legacy tags.
#guard ([0x01, 0x02, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8).all (fun k =>
  (VerifyReport.decode (sampleReport.encode.set! 4 k)).isOk == false)
-- Legacy RevealConstantInfo (0x52) and MarginTable (0x4D) are not valid ToolReportKind values.
#guard ToolReportKind.ofTag? 0x4D == none
#guard ToolReportKind.ofTag? 0x52 == none
-- Unified E9 10 BenchReportKind round-trip and cross-variant negative guards.
private def sampleBench : CryptoMicroBenchReport :=
  { mode := 0x04, iters := 1024, totalBytes := 131072, elapsedNs := 1000000,
    mibPerSec := 125, checksum := ByteArray.mk (Array.replicate 64 0x42) }
#guard match CryptoMicroBenchReport.encode sampleBench with
  | .ok bs =>
    bs.size == 102 &&
    match CryptoMicroBenchReport.decode bs with
    | .ok r => r == sampleBench
    | .error _ => false
  | .error _ => false
#guard match CryptoMicroBenchReport.encode sampleBench with
  | .ok bs =>
    ([0x00, 0x02, 0x04, 0x0D, 0xFF] : List UInt8).all (fun k =>
      (CryptoMicroBenchReport.decode (bs.set! 4 k)).isOk == false) &&
    (CryptoMicroBenchReport.decode (bs.push 0x00)).isOk == false
  | .error _ => false
#guard (truncateUtf8Bytes (String.ofList (List.replicate 5000 'a')) SHOWN_CAP).2 == true
#guard (truncateUtf8Bytes (String.ofList (List.replicate 5000 'a')) SHOWN_CAP).1.toUTF8.size == SHOWN_CAP
#guard (truncateUtf8Bytes (String.ofList (List.replicate 70000 'b')) GOAL_CAP).2 == true
#guard (truncateUtf8Bytes (String.ofList (List.replicate 70000 'b')) GOAL_CAP).1.toUTF8.size == GOAL_CAP
-- Multibyte UTF-8 boundary check: 2-byte 'é' (C3 A9) must never be split mid-codepoint.
#guard (truncateUtf8Bytes (String.ofList (List.replicate 2050 'é')) SHOWN_CAP).1.toUTF8.size == SHOWN_CAP
#guard (truncateUtf8Bytes (String.ofList (List.replicate 2050 'é')) (SHOWN_CAP - 1)).1.toUTF8.size == SHOWN_CAP - 2

end Ix.Diagnostics
end

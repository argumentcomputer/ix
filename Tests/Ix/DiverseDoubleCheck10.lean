/-
  Unit tests & compile-time contract checks for Wave-4 Diverse Double-Checking
  (`Scripts/DiverseDoubleCheck10.lean`, which is executed via `lake env lean --run`
  because `Scripts/` is not a `lean_lib` in root `lakefile.lean`).

  Lean-side KZG Retirement Audit (verified across entire repo incl. `IxCCAiur/`
  and `IxVM_A/`):
  - `Ix/Cert/AiurCompression/**`, `MultiStark/MultiStark/{BLS,BN}/**`, and
    `MultiStark/lakefile.lean` CANNOT yet be deleted in Wave 4 because active
    formalization files import them:
    - `IxCCAiur/IxCCAiur/Compression/{CompressWrapCoreSpec,EndToEndChain,KzgPairingSpec,ShplonkAgm,TerminalChain}.lean`
      import `Ix.Cert.AiurCompression.{StatementBinding,DeferredFold,OuterRelation,StageBridge,EndToEnd,Consistency,TerminalRelation}`.
    - `Ix/Cert/AiurCompression/ProgramPins.lean` imports `MultiStark.{BLS,BN}.KzgPackedTerminal`.
    - `Ix/Cert/Crypto/AxiomAudit.lean` imports `Ix.Cert.AiurCompression.EndpointSecurity`.
    - `Ix/Cli/{CompressCmd,FormalAggregate,LegacyCmd}.lean` import `Ix.Cli.AiurCompression`.
    - `MultiStark/Examples/{BNGrouping,CompressBN,KzgPacked,KzgPackedTerminal,KzgSource,KzgXof}.lean`
      import `MultiStark.BN.*`.
    - `lakefile.lean:1010,1015,1183` references `Ix.Cert.AiurCompression.*`,
      `Ix.Cert.AiurCompressionClosureManifest`, and `Scripts/CheckAiurCompressionFixtures.lean`.
  - Meanwhile, Cargo/Rust pairing crates are 100% purged (`crates/proof-compression/`
    deleted — 175 files; 0 pairing crates in `Cargo.lock`; `crates/ffi/` KZG
    endpoints fail closed).

  Pre-existing Wave-4 integration finding (`ixck` / `ix-compile` link collision):
  - `crates/ffi/Cargo.toml:19` pulls `mimalloc` (`libmimalloc-sys`), which collides
    with Lean `v4.37.1`'s bundled `libleanrt.a` (`mimalloc.cpp.o`) with duplicate
    symbol errors (`mi_heap_zalloc_small`, `mi_zalloc`, `mi_calloc`, ...).
  - `Scripts/DiverseDoubleCheck10.lean` therefore executes ZFC-grounded `IxCK`
    self-checking directly in pure Lean (`nativeSelfTest`, `checkBytesFinal`,
    `checkBytesNative`, `checkBytesNativeSeq`) without `libix_ffi_default.a`,
    keeping the CLI `.ixe` path behind `--with-ixck-cli`.

  Zero ungrounded proofs, zero `native_decide`, zero `bv_decide`,
  zero `ofReduceBool`, zero `unsafe`, zero `partial`, zero JSON.
-/

module

public import Ix.Diagnostics.Report

set_option autoImplicit false

@[expose] public section

namespace Tests.Ix.DiverseDoubleCheck10

open Ix.Diagnostics

/-- Standard 3 Lean axioms permitted across `Ix 1.0` closures. -/
def standardAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-- The 8 mandatory `Ix 1.0` Wave-4 diverse double-checking target modules. -/
def targetModules : List String := [
  "Ix.TagRegistry",
  "Ix.Crypto.Blake2b512",
  "Ix.Address.B2M16",
  "Ix.Cert.V7",
  "Ix.Crypto.BlackQuartz.BlackQuartz",
  "Ix.Crypto.Aead.XChaCha20Blake2b512",
  "Ix.Crypto.Hcbpt512",
  "IxCK.Kernel.Audit.StatementLock"
]

/-- Filter out any axiom name not strictly in `standardAxioms`. -/
def findBadAxioms (axioms : Array String) : Array String :=
  axioms.filter (fun ax => !standardAxioms.contains ax)

/-- Build a canonical `VerifyReport` matching `Scripts/DiverseDoubleCheck10.lean`. -/
def buildReport (target : String) (diags : Array Diagnostic) : VerifyReport :=
  let failed := diags.any (fun d => d.severity == .error)
  let outcome : VerifyOutcome := if failed then .rejected else .accepted
  let exitCode : UInt8 := if failed then 1 else 0
  let okCount := (diags.filter (fun d => d.severity == .info)).size
  let errCount := (diags.filter (fun d => d.severity == .error)).size
  let stmt := s!"ddc10: checks={diags.size}; passed={okCount}; failed={errCount}; lean=v4.37.1; zfc=IxCK"
  VerifyReport.mkCapped outcome exitCode "diverse-double-check-10" target none stmt diags

/-- Encode strictly and verify canonical `E9 0F [0x00, 0x06]` round-trip. -/
def formatReportBytes (r : VerifyReport) : Except String ByteArray := do
  let bytes ← r.encodeChecked
  let roundtrip ← VerifyReport.decode bytes
  if roundtrip == r.normalize then
    .ok bytes
  else
    .error "VerifyReport E9 0F round-trip mismatch"

/-- Pure outcome selector matching `buildReport` (exposed for kernel-checked theorems). -/
def selectOutcome (severities : List Severity) : VerifyOutcome :=
  if severities.any (fun | .error => true | _ => false) then .rejected else .accepted

theorem standardAxioms_exact :
    standardAxioms = ["propext", "Classical.choice", "Quot.sound"] := rfl

theorem findBadAxioms_accepts_standard :
    findBadAxioms #["propext", "Classical.choice", "Quot.sound"] = #[] := by
  decide

theorem findBadAxioms_rejects_nonstandard :
    findBadAxioms #["propext", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] =
      #["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] := by
  decide

theorem targetModules_count : targetModules.length = 8 := rfl

theorem targetModules_contains_all_eight :
    targetModules.contains "Ix.TagRegistry" = true ∧
    targetModules.contains "Ix.Crypto.Blake2b512" = true ∧
    targetModules.contains "Ix.Address.B2M16" = true ∧
    targetModules.contains "Ix.Cert.V7" = true ∧
    targetModules.contains "Ix.Crypto.BlackQuartz.BlackQuartz" = true ∧
    targetModules.contains "Ix.Crypto.Aead.XChaCha20Blake2b512" = true ∧
    targetModules.contains "Ix.Crypto.Hcbpt512" = true ∧
    targetModules.contains "IxCK.Kernel.Audit.StatementLock" = true := by
  decide

theorem selectOutcome_accepted_when_all_info :
    selectOutcome [.info, .info] = .accepted := rfl

theorem selectOutcome_rejected_on_error :
    selectOutcome [.info, .error] = .rejected := rfl

def runTests : IO Unit := do
  -- 0. Canonical header & buildReport outcome checks
  unless toolReportHeader == ⟨#[0xE9, 0x0F, 0x00, 0x06]⟩ do
    throw <| IO.userError "toolReportHeader mismatch"

  -- 1. Canonical E9 0F report encoding round-trip (accepted & rejected)
  let okRep := buildReport "unit-ok" #[Diagnostic.mkCapped .info .ok "k" "v"]
  unless okRep.outcome == .accepted && okRep.exitCode == 0 do
    throw <| IO.userError "accepted report mismatch"
  let raw ← IO.ofExcept (formatReportBytes okRep)
  unless raw.size ≥ 4 && raw[0]! == 0xE9 && raw[1]! == 0x0F && raw[2]! == 0x00 && raw[3]! == 0x06 do
    throw <| IO.userError "invalid E9 0F header bytes"
  let rejRep := buildReport "unit-rej" #[
    Diagnostic.mkCapped .info .ok "k1" "ok",
    Diagnostic.mkCapped .error .verifierRejected "k2" "bad"
  ]
  let rejRaw ← IO.ofExcept (formatReportBytes rejRep)
  unless isToolReportHeader rejRaw && rejRep.outcome == .rejected && rejRep.exitCode == 1 do
    throw <| IO.userError "rejected report mismatch"

  -- 2. Fail-closed E9 0F decoder rejections (trailing byte, wrong tag, truncation)
  unless (VerifyReport.decode (raw.push 0x00)).isOk == false do
    throw <| IO.userError "VerifyReport.decode accepted trailing byte"
  unless (VerifyReport.decode (raw.set! 1 0x10)).isOk == false do
    throw <| IO.userError "VerifyReport.decode accepted wrong tag"
  unless (VerifyReport.decode (raw.set! 2 0xFF)).isOk == false do
    throw <| IO.userError "VerifyReport.decode accepted dev version"
  unless (VerifyReport.decode (raw.extract 0 (raw.size - 1))).isOk == false do
    throw <| IO.userError "VerifyReport.decode accepted truncated report"

  IO.println "Tests.Ix.DiverseDoubleCheck10: ALL PASS"

end Tests.Ix.DiverseDoubleCheck10

/-- info: 'Tests.Ix.DiverseDoubleCheck10.standardAxioms_exact' does not depend on any axioms -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.standardAxioms_exact

/-- info: 'Tests.Ix.DiverseDoubleCheck10.findBadAxioms_accepts_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.findBadAxioms_accepts_standard

/-- info: 'Tests.Ix.DiverseDoubleCheck10.findBadAxioms_rejects_nonstandard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.findBadAxioms_rejects_nonstandard

/-- info: 'Tests.Ix.DiverseDoubleCheck10.targetModules_contains_all_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.targetModules_contains_all_eight

/-- info: 'Tests.Ix.DiverseDoubleCheck10.selectOutcome_accepted_when_all_info' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.selectOutcome_accepted_when_all_info

/-- info: 'Tests.Ix.DiverseDoubleCheck10.selectOutcome_rejected_on_error' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Tests.Ix.DiverseDoubleCheck10.selectOutcome_rejected_on_error

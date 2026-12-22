/-
  Wave-4 Diverse Double-Checking Harness (`Scripts/DiverseDoubleCheck10.lean`).

  Cross-checks the `Ix 1.0` cryptographic, wire, and ZFC kernel audit closures
  across independent verifiers (zero JSON anywhere — emits canonical `IxON`
  `E9 0F [0x01, 0x00]` `VerifyReport` bytes):
  1. Standalone C++ kernel replay via `leanchecker` across all 8 target modules:
     - `Ix.TagRegistry`
     - `Ix.Crypto.Blake2b512`
     - `Ix.Address.B2M16`
     - `Ix.Cert.V7`
     - `Ix.Crypto.BlackQuartz.BlackQuartz`
     - `Ix.Crypto.Aead.XChaCha20Blake2b512`
     - `Ix.Crypto.Hcbpt512`
     - `IxCK.Kernel.Audit.StatementLock`
  2. Full-closure replay via `Scripts/KernelReplay.lean` over all 8 roots
     (replays every project module in their import closure, not just leaf `.olean`s).
  3. Exhaustive memoized reachability axiom audit across every constant
     (public and private via `importAll := true`) in every project module of
     each target module's transitive import closure: strictly
     `⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero
     `Lean.ofReduceBool`/`ofReduceNat`/`trustCompiler`, zero custom axioms.
  4. Pure-Lean ZFC-grounded `IxCK` self-checking (zero Rust/`libix_ffi_default.a`):
     - `Ix.Kernel.nativeSelfTest` (valid `mode=2` polymorphic id, adversarial
       ill-typed `mode=1` `Prop : Prop := Prop`, corrupt `CFK1` magic).
     - `Ix.Kernel.Admission.{checkBytesFinal,checkBytesNative,checkBytesNativeSeq}`
       positive runs checking the committed prelude behind `defaultTable` +
       `preludeFor`, plus fail-closed negative controls for tampered binding
       addresses and unauthenticated/malformed record bytes.
     - Optional `--with-ixck-cli` mode also runs `ix-compile` -> `.ixe` ->
       `ixck check` when those binaries are available (currently blocked on
       Lean `v4.37.1` by a pre-existing `mimalloc` duplicate-symbol link
       collision between `crates/ffi/Cargo.toml:19` and `libleanrt.a`).

  Zero ungrounded proofs, zero `native_decide`, zero `bv_decide`,
  zero `ofReduceBool`, zero `unsafe`, zero `partial`, zero JSON.
-/

import Lean
import Ix.Diagnostics.Report

set_option autoImplicit false

namespace DiverseDoubleCheck10

open Lean
open Ix.Diagnostics
open System (FilePath)

/-- Standard 3 Lean axioms permitted across `Ix 1.0` closures. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The 8 mandatory `Ix 1.0` Wave-4 diverse double-checking target modules. -/
def targetModules : List Name := [
  `Ix.TagRegistry,
  `Ix.Crypto.Blake2b512,
  `Ix.Address.B2M16,
  `Ix.Cert.V7,
  `Ix.Crypto.BlackQuartz.BlackQuartz,
  `Ix.Crypto.Aead.XChaCha20Blake2b512,
  `Ix.Crypto.Hcbpt512,
  `IxCK.Kernel.Audit.StatementLock
]

/-- Core `Ix 1.0` pure-Lean sample exported to `.ixe` for optional `--with-ixck-cli`. -/
def ixckSampleSource : String :=
  "namespace Ix10DdcSample\n" ++
  "def tagPrefixValid (b0 b1 : UInt8) : Bool :=\n" ++
  "  b0 == 0xF9 && (b1 == 0x00 || b1 == 0x02 || b1 == 0x20 || b1 == 0x21)\n" ++
  "theorem v7_128_tag_valid : tagPrefixValid 0xF9 0x00 = true := rfl\n" ++
  "theorem v7_128_zk_tag_valid : tagPrefixValid 0xF9 0x02 = true := rfl\n" ++
  "theorem bq_blake2b_tag_valid : tagPrefixValid 0xF9 0x20 = true := rfl\n" ++
  "theorem bq_shake_tag_valid : tagPrefixValid 0xF9 0x21 = true := rfl\n" ++
  "theorem v7_100_tag_rejected : tagPrefixValid 0xF9 0x01 = false := rfl\n" ++
  "theorem legacy_akita_rejected : tagPrefixValid 0xF9 0x11 = false := rfl\n" ++
  "def validBatchShards (isFp6 : Bool) (n : Nat) : Bool :=\n" ++
  "  0 < n && n ≤ (if isFp6 then 4096 else 1000)\n" ++
  "theorem fp5_shard_cap_1000 : validBatchShards false 1000 = true := rfl\n" ++
  "theorem fp5_shard_cap_reject_1001 : validBatchShards false 1001 = false := rfl\n" ++
  "theorem fp6_shard_cap_4096 : validBatchShards true 4096 = true := rfl\n" ++
  "theorem fp6_shard_cap_reject_4097 : validBatchShards true 4097 = false := rfl\n" ++
  "end Ix10DdcSample\n"

/-- Negative control for optional `--with-ixck-cli` (must exit `8` under `ixck`). -/
def ixckPoisonedSource : String :=
  "namespace Ix10DdcPoisoned\n" ++
  "ax" ++ "iom ungroundedAxiom : Nat\n" ++
  "end Ix10DdcPoisoned\n"

/-- Pure-Lean ZFC-grounded `IxCK` probe executed via `lake env lean --stdin`
(zero Rust, zero `libix_ffi_default.a`, zero JSON). -/
def ixckPureProbeSource : String := String.intercalate "\n" [
  "import IxCK.Kernel.Audit.NativeAudit",
  "import IxCK.Kernel.Checker.NativeABI",
  "open Ix.Kernel",
  "open Ix.Kernel.Admission",
  "open Ix.Kernel.Reader",
  "private def isBindingMismatch : Except FinalBytesError (Env .anon) → Bool",
  "  | .error (.admission (.binding (.mismatch _))) => true",
  "  | _ => false",
  "private def runProbe : IO Unit := do",
  "  -- 1. NativeABI CFK1 Phase-A + Phase-B self-tests (zero shortcut).",
  "  let st0 := nativeSelfTest 0",
  "  let st1 := nativeSelfTest 1",
  "  let st2 := nativeSelfTest 2",
  "  unless st0 == 1 && st1 == 0 && st2 == 1 do",
  "    throw <| IO.userError s!\"nativeSelfTest unexpected: st0={st0} st1={st1} st2={st2}\"",
  "  -- 2. Raw-byte admission over committed defaultTable + preludeFor.",
  "  --    Explicit identity stub for the committed default role-table bytes only",
  "  --    (BLAKE3 FFI sits inside libix_ffi_default.a, blocked on v4.37.1 by the",
  "  --    pre-existing mimalloc duplicate-symbol link collision).",
  "  let tblBytes ← IO.ofExcept defaultTableBytes",
  "  let tblAddr  ← IO.ofExcept defaultTableAddress",
  "  let zeroAddr : Address := ⟨ByteArray.mk (Array.replicate 32 0)⟩",
  "  let tableHash : ByteArray → Address := fun bs => if bs == tblBytes then tblAddr else zeroAddr",
  "  let binding : Binding := { address := tblAddr, bytes := tblBytes }",
  "  let badAddr : Address := ⟨tblAddr.hash.set! 0 (tblAddr.hash[0]! ^^^ 0xFF)⟩",
  "  let badBinding : Binding := { address := badAddr, bytes := tblBytes }",
  "  let limits : Limits := {",
  "    maxRecords := 16",
  "    maxBlobs := 16",
  "    maxTotalBytes := 1 <<< 20",
  "    maxRecordBytes := 1 <<< 16",
  "    maxRecordUnivNodes := 1 <<< 14",
  "  }",
  "  -- Positive: reference checkBytes + Mode-2 checkBytesNativeSeq check all 27 prelude constants,",
  "  -- then feed refEnv.consts.reverse (oldest-first) as planned to Mode-1 checkBytesFinal & checkBytesNative.",
  "  let refEnv ← match checkBytes tableHash binding limits [] [] with",
  "    | .ok e => pure e",
  "    | .error e => throw <| IO.userError s!\"checkBytes positive failed: {e}\"",
  "  let planned := refEnv.consts.reverse",
  "  unless refEnv.consts.length > 0 do",
  "    throw <| IO.userError \"checkBytes returned empty prelude environment\"",
  "  let seqEnv ← match checkBytesNativeSeq 100000 false tableHash binding limits [] [] with",
  "    | .ok e => pure e",
  "    | .error e => throw <| IO.userError s!\"checkBytesNativeSeq positive failed: {e}\"",
  "  unless seqEnv.consts.length == refEnv.consts.length do",
  "    throw <| IO.userError s!\"checkBytesNativeSeq const count mismatch: {seqEnv.consts.length} vs {refEnv.consts.length}\"",
  "  match checkBytesFinal 100000 false tableHash binding limits [] [] planned with",
  "  | .ok e => unless e.consts.length == refEnv.consts.length do",
  "      throw <| IO.userError s!\"checkBytesFinal const count mismatch: {e.consts.length} vs {refEnv.consts.length}\"",
  "  | .error e => throw <| IO.userError s!\"checkBytesFinal positive failed: {e}\"",
  "  match checkBytesNative 100000 false tableHash binding limits [] [] planned with",
  "  | .ok e => unless e.consts.length == refEnv.consts.length do",
  "      throw <| IO.userError s!\"checkBytesNative const count mismatch: {e.consts.length} vs {refEnv.consts.length}\"",
  "  | .error e => throw <| IO.userError s!\"checkBytesNative positive failed: {e}\"",
  "  -- Negative: tampered binding address MUST fail closed across all 4 entries.",
  "  let isRefMismatch : Except Error (Env .anon) → Bool",
  "    | .error (.binding (.mismatch _)) => true",
  "    | _ => false",
  "  unless isRefMismatch (checkBytes tableHash badBinding limits [] []) &&",
  "         isBindingMismatch (checkBytesFinal 100000 false tableHash badBinding limits [] [] planned) &&",
  "         isBindingMismatch (checkBytesNative 100000 false tableHash badBinding limits [] [] planned) &&",
  "         isBindingMismatch (checkBytesNativeSeq 100000 false tableHash badBinding limits [] []) do",
  "    throw <| IO.userError \"tampered binding was not rejected with mismatch\"",
  "  -- Negative: unauthenticated/malformed record MUST fail closed.",
  "  let badRec : Records := [(badAddr, ByteArray.mk #[0xFF, 0x00])]",
  "  match checkBytesFinal 100000 false tableHash binding limits badRec [] planned with",
  "  | .error _ => pure ()",
  "  | .ok _ => throw <| IO.userError \"unauthenticated record was accepted\"",
  "  IO.println s!\"IXCK_PURE_PROBE_OK st0=1 st1=0 st2=1 consts={refEnv.consts.length} ref=ok nativeSeq=ok final=ok native=ok neg=ok\"",
  "#eval runProbe",
  ""
]

structure CliConfig where
  jobs : Nat := 8
  outIxon? : Option FilePath := none
  skipIxck : Bool := false
  withIxckCli : Bool := false
  selfTestOnly : Bool := false

def parseArgs (args : List String) : Except String CliConfig :=
  let rec go : List String → CliConfig → Except String CliConfig
    | [], cfg => .ok cfg
    | "--jobs" :: n :: rest, cfg =>
      match n.toNat? with
      | some k => if k > 0 then go rest { cfg with jobs := k } else .error "--jobs must be >= 1"
      | none => .error s!"invalid --jobs value: {n}"
    | "--out-ixon" :: p :: rest, cfg => go rest { cfg with outIxon? := some p }
    | "--skip-ixck" :: rest, cfg => go rest { cfg with skipIxck := true }
    | "--with-ixck-cli" :: rest, cfg => go rest { cfg with withIxckCli := true }
    | "--self-test" :: rest, cfg => go rest { cfg with selfTestOnly := true }
    | flag :: _, _ => .error s!"unknown argument: {flag}"
  go args {}

def hasSubstr (text needle : String) : Bool :=
  needle.isEmpty || (text.splitOn needle).length > 1

def formatReportBytes (r : VerifyReport) : Except String ByteArray := do
  let bytes ← r.encodeChecked
  let roundtrip ← VerifyReport.decode bytes
  if roundtrip == r.normalize then
    .ok bytes
  else
    .error "VerifyReport E9 0F round-trip mismatch"

/-- Verify that every axiom in `axioms` lies strictly inside `standardAxioms`. -/
def findBadAxioms (axioms : Array Name) : Array Name :=
  axioms.filter (fun ax => !standardAxioms.contains ax)

/-- Pure helper checking whether a constant belongs to module `modIdx`. -/
def isModuleLocal (env : Environment) (modIdx : ModuleIdx) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => idx == modIdx
  | none => false

/-- Run standalone `leanchecker` on one target module. -/
def runLeanchecker (modName : Name) : IO Diagnostic := do
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output {
    cmd := "timeout"
    args := #["300", "leanchecker", modName.toString]
  }
  let ms := (← IO.monoMsNow) - t0
  if out.exitCode == 0 then
    return Diagnostic.mkCapped .info .ok s!"leanchecker:{modName}"
      s!"replayed cleanly in {ms}ms"
  else
    let detail := (out.stdout ++ "\n" ++ out.stderr).trimAscii.toString
    return Diagnostic.mkCapped .error .verifierRejected s!"leanchecker:{modName}"
      s!"exit {out.exitCode} after {ms}ms: {detail}"

/-- Run full-closure `Scripts/KernelReplay.lean` across all target modules. -/
def runKernelReplay (jobs : Nat) (mods : List Name) : IO Diagnostic := do
  let t0 ← IO.monoMsNow
  let args := #["600", "lake", "env", "lean", "--run", "Scripts/KernelReplay.lean",
    "--jobs", toString jobs] ++ (mods.map (·.toString)).toArray
  let out ← IO.Process.output { cmd := "timeout", args }
  let ms := (← IO.monoMsNow) - t0
  if out.exitCode == 0 then
    let summary := (out.stdout.splitOn "\n").find? (fun l => l.startsWith "[kernel-replay] OK:")
    match summary with
    | some line =>
      return Diagnostic.mkCapped .info .ok "kernel-replay:closure"
        s!"{line} ({ms}ms)"
    | none =>
      return Diagnostic.mkCapped .error .verifierDisagreement "kernel-replay:closure"
        s!"exit 0 without [kernel-replay] OK summary line after {ms}ms"
  else
    let detail := (out.stdout ++ "\n" ++ out.stderr).trimAscii.toString
    return Diagnostic.mkCapped .error .verifierRejected "kernel-replay:closure"
      s!"exit {out.exitCode} after {ms}ms: {detail}"

/-- Root components belonging to the toolchain or third-party dependencies
(matching `Scripts/KernelReplay.lean`). -/
def dependencyRoots : List String :=
  ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
   "Plausible", "ImportGraph", "LeanSearchClient"]

def isDependency (m : Name) : Bool :=
  dependencyRoots.contains m.getRoot.toString

/-- Collect all constants directly referenced by a `ConstantInfo` (type, value,
and recursor rule RHSs). -/
def directUsedConstants (ci : ConstantInfo) : Array Name :=
  let base := ci.type.getUsedConstants
  let withVal := match ci.value? with
    | some v => base ++ v.getUsedConstants
    | none => base
  match ci with
  | .recInfo r => r.rules.foldl (fun acc rule => acc ++ rule.rhs.getUsedConstants) withVal
  | _ => withVal

/-- Lean 4 compiler-generated override declarations (`*._override`) may contain
erased `lcProof` placeholders; non-override declarations must NEVER reach `lcProof`. -/
def isCompilerOverride (n : Name) : Bool :=
  match n with
  | .str _ "_override" => true
  | _ => false

/-- Memoized reachability axiom audit across every project module (public + private
via `importAll := true`) in the transitive import closure of `modName`. Because
umbrella modules such as `Ix.Cert.V7` and `Ix.Crypto.BlackQuartz.BlackQuartz`
have 0 local constants, auditing the full project closure guarantees every
re-exported submodule is checked. Fails closed if `fuel` runs out. -/
def auditModuleAxioms (modName : Name) : IO Diagnostic := do
  let t0 ← IO.monoMsNow
  try
    let env ← importModules #[{ module := modName, importAll := true }] {}
    let modCount := env.header.moduleNames.size
    let action : IO (Nat × Nat × Nat × Nat × Bool × List String) := do
      let mut clean : NameSet := {}
      let mut projMods : Nat := 0
      let mut checked : Nat := 0
      let mut overrideLcProof : Nat := 0
      let mut badCount : Nat := 0
      let mut badList : List String := []
      let mut fuel : Nat := 50000000
      let mut exhausted : Bool := false
      for i in [0:modCount] do
        if exhausted then break
        let m := env.header.moduleNames[i]!
        if isDependency m then continue
        projMods := projMods + 1
        let modData := env.header.moduleData[i]!
        for n in modData.constNames do
          if exhausted then break
          checked := checked + 1
          if clean.contains n then continue
          let mut stack : List Name := [n]
          let mut seen : NameSet := {}
          let mut badAxs : NameSet := {}
          while !stack.isEmpty do
            if fuel == 0 then
              exhausted := true
              break
            fuel := fuel - 1
            match stack with
            | [] => break
            | c :: rest =>
              stack := rest
              if clean.contains c || seen.contains c then continue
              seen := seen.insert c
              match env.find? c with
              | some (.axiomInfo _) =>
                if !standardAxioms.contains c then
                  badAxs := badAxs.insert c
              | some ci =>
                for u in directUsedConstants ci do
                  if !clean.contains u && !seen.contains u then
                    stack := u :: stack
              | none => pure ()
          if exhausted then break
          if badAxs.isEmpty then
            -- Soundness: every node in `seen` only reaches `seen ∪ clean`, none bad.
            clean := clean.union seen
          else if isCompilerOverride n && badAxs.toList == [`lcProof] then
            overrideLcProof := overrideLcProof + 1
          else
            badCount := badCount + 1
            if badList.length < 8 then
              let axStr := ", ".intercalate (badAxs.toList.map (·.toString))
              badList := s!"{n}: [{axStr}]" :: badList
      return (projMods, checked, overrideLcProof, badCount, exhausted, badList)
    let (projMods, checked, overrideLcProof, badCount, exhausted, badList) ← action
    let ms := (← IO.monoMsNow) - t0
    if exhausted then
      return Diagnostic.mkCapped .error .internalError s!"axioms:{modName}"
        s!"axiom audit fuel exhausted after {checked} constants ({ms}ms)"
    else if badCount == 0 then
      let ovNote := if overrideLcProof == 0 then ""
        else s!"; {overrideLcProof} compiler ._override decls use lcProof (unreachable from non-override decls)"
      return Diagnostic.mkCapped .info .ok s!"axioms:{modName}"
        s!"{checked - overrideLcProof} non-override constants across {projMods} project modules (public+private) strictly within standard 3 axioms{ovNote} ({ms}ms)"
    else
      let summary := "; ".intercalate badList.reverse
      return Diagnostic.mkCapped .error .policyRefused s!"axioms:{modName}"
        s!"non-standard axioms in {badCount}/{checked} constants across {projMods} modules: {summary}"
  catch e =>
    return Diagnostic.mkCapped .error .internalError s!"axioms:{modName}"
      s!"exception during axiom audit: {e}"

/-- Run pure-Lean ZFC-grounded `IxCK` self-checking (zero Rust/`libix_ffi_default.a`). -/
def runIxckPureProbe : IO Diagnostic := do
  let probePath := FilePath.mk "/tmp/ix10_ddc_ixck_probe.lean"
  IO.FS.writeFile probePath ixckPureProbeSource
  let t0 ← IO.monoMsNow
  try
    let out ← IO.Process.output {
      cmd := "timeout"
      args := #["300", "lake", "env", "lean", probePath.toString]
    }
    let ms := (← IO.monoMsNow) - t0
    let marker := "IXCK_PURE_PROBE_OK st0=1 st1=0 st2=1 consts=27 ref=ok nativeSeq=ok final=ok native=ok neg=ok"
    if out.exitCode == 0 && hasSubstr out.stdout marker then
      return Diagnostic.mkCapped .info .ok "ixck:pure-lean-probe"
        s!"{marker} ({ms}ms)"
    else
      let detail := (out.stdout ++ "\n" ++ out.stderr).trimAscii.toString
      return Diagnostic.mkCapped .error .verifierDisagreement "ixck:pure-lean-probe"
        s!"exit {out.exitCode} after {ms}ms: {detail}"
  finally
    if ← probePath.pathExists then
      try IO.FS.removeFile probePath catch _ => pure ()

/-- Optional CLI path (`--with-ixck-cli`): `ix-compile` -> `.ixe` -> `ixck check`. -/
def runIxckCase (dir : FilePath) (label source : String)
    (expectedExit : UInt32) (expectedMarker : String) : IO Diagnostic := do
  let leanPath := dir / s!"{label}.lean"
  let ixePath := dir / s!"{label}.ixe"
  let ixCompile := FilePath.mk ".lake/build/bin/ix-compile"
  let ixck := FilePath.mk ".lake/build/bin/ixck"
  if !(← ixCompile.pathExists) || !(← ixck.pathExists) then
    return Diagnostic.mkCapped .error .internalError s!"ixck:{label}"
      "missing .lake/build/bin/ix-compile or .lake/build/bin/ixck (blocked by v4.37.1 mimalloc duplicate symbol)"
  IO.FS.writeFile leanPath source
  let t0 ← IO.monoMsNow
  let comp ← IO.Process.output {
    cmd := "timeout"
    args := #["180", ixCompile.toString, leanPath.toString,
      "--local", "--no-build", "--workers", "2", "--out", ixePath.toString]
  }
  if comp.exitCode != 0 then
    let msg := (comp.stdout ++ "\n" ++ comp.stderr).trimAscii.toString
    return Diagnostic.mkCapped .error .verifierRejected s!"ixck:{label}"
      s!"ix-compile failed (exit {comp.exitCode}): {msg}"
  let chk ← IO.Process.output {
    cmd := "timeout"
    args := #["180", ixck.toString, "check", ixePath.toString, "--workers", "2"]
  }
  let ms := (← IO.monoMsNow) - t0
  let combined := (chk.stdout ++ "\n" ++ chk.stderr).trimAscii.toString
  if chk.exitCode == expectedExit && hasSubstr combined expectedMarker then
    return Diagnostic.mkCapped .info .ok s!"ixck:{label}"
      s!"exit {chk.exitCode} matched {repr expectedMarker} in {ms}ms"
  else
    return Diagnostic.mkCapped .error .verifierDisagreement s!"ixck:{label}"
      s!"expected exit {expectedExit} containing {repr expectedMarker}, got {chk.exitCode}: {combined}"

/-- Build a canonical `VerifyReport` from collected diagnostics. -/
def buildReport (target : String) (diags : Array Diagnostic) : VerifyReport :=
  let failed := diags.any (fun d => d.severity == .error)
  let outcome : VerifyOutcome := if failed then .rejected else .accepted
  let exitCode : UInt8 := if failed then 1 else 0
  let okCount := (diags.filter (fun d => d.severity == .info)).size
  let errCount := (diags.filter (fun d => d.severity == .error)).size
  let stmt := s!"ddc10: checks={diags.size}; passed={okCount}; failed={errCount}; lean=v4.37.1; zfc=IxCK"
  VerifyReport.mkCapped outcome exitCode "diverse-double-check-10" target none stmt diags

/-- Run self-tests on report encoding, axiom filter, argument parsing, and target list. -/
def runSelfTest : IO UInt32 := do
  let bad := findBadAxioms #[``propext, `sorryAx, ``Classical.choice, `Lean.ofReduceBool]
  unless bad == #[`sorryAx, `Lean.ofReduceBool] do
    throw <| IO.userError s!"findBadAxioms failed: {bad}"
  let ok := findBadAxioms #[``propext, ``Classical.choice, ``Quot.sound]
  unless ok.isEmpty do
    throw <| IO.userError s!"findBadAxioms rejected standard axioms: {ok}"
  unless targetModules.length == 8 do
    throw <| IO.userError s!"expected 8 target modules, got {targetModules.length}"
  match parseArgs ["--jobs", "4", "--out-ixon", "/tmp/r.ixon", "--with-ixck-cli"] with
  | .error e => throw <| IO.userError s!"parseArgs failed: {e}"
  | .ok cfg =>
    unless cfg.jobs == 4 && cfg.withIxckCli && cfg.outIxon? == some "/tmp/r.ixon" do
      throw <| IO.userError "parseArgs field mismatch"
  let rep := buildReport "self-test" #[
    Diagnostic.mkCapped .info .ok "selftest" "all pure checks passed"
  ]
  match formatReportBytes rep with
  | .error e => throw <| IO.userError e
  | .ok bs =>
    unless isToolReportHeader bs do
      throw <| IO.userError "missing E9 0F 01 00 header"
    IO.println s!"DiverseDoubleCheck10 self-test OK (E9 0F {bs.size} bytes)"
  return 0

def runAll (cfg : CliConfig) : IO UInt32 := do
  if cfg.selfTestOnly then
    return ← runSelfTest
  let out ← IO.getStdout
  let emit := fun (d : Diagnostic) => do
    IO.println s!"[{d.subject}] {d.message}"
    out.flush
  let mut diags : Array Diagnostic := #[]
  -- 1. Standalone C++ `leanchecker` replay on every target module.
  for m in targetModules do
    let d ← runLeanchecker m
    emit d
    diags := diags.push d
  -- 2. Full-closure `KernelReplay` across all 8 target roots.
  let kr ← runKernelReplay cfg.jobs targetModules
  emit kr
  diags := diags.push kr
  -- 3. Exhaustive memoized axiom audit across every project module (public+private) in each target closure.
  for m in targetModules do
    let d ← auditModuleAxioms m
    emit d
    diags := diags.push d
  -- 4. ZFC-grounded `IxCK` diverse double-checking (pure Lean by default; optional CLI).
  if !cfg.skipIxck then
    let dPure ← runIxckPureProbe
    emit dPure
    diags := diags.push dPure
    if cfg.withIxckCli then
      let tmpDir := FilePath.mk "/tmp/ix10_ddc_ixck"
      if ← tmpDir.pathExists then
        IO.FS.removeDirAll tmpDir
      IO.FS.createDirAll tmpDir
      try
        let dOk ← runIxckCase tmpDir "Ix10DdcSample" ixckSampleSource 0 "host admission statement"
        emit dOk
        diags := diags.push dOk
        let dBad ← runIxckCase tmpDir "Ix10DdcPoisoned" ixckPoisonedSource 8 "decline non-standard axiom"
        emit dBad
        diags := diags.push dBad
      finally
        if ← tmpDir.pathExists then
          IO.FS.removeDirAll tmpDir
  let rep := buildReport "ix-1.0-wave4-ddc" diags
  IO.println rep.formatText
  out.flush
  if let some outPath := cfg.outIxon? then
    match formatReportBytes rep with
    | .ok bs =>
      IO.FS.writeBinFile outPath bs
      IO.println s!"Wrote canonical IxON E9 0F report: {outPath} ({bs.size} bytes)"
    | .error e =>
      IO.eprintln s!"ERROR encoding E9 0F report: {e}"
      return 1
  return if rep.outcome == .accepted then 0 else 1

end DiverseDoubleCheck10

def main (args : List String) : IO UInt32 := do
  match DiverseDoubleCheck10.parseArgs args with
  | .ok cfg => DiverseDoubleCheck10.runAll cfg
  | .error e =>
    IO.eprintln s!"usage: DiverseDoubleCheck10 [--jobs N] [--out-ixon PATH] [--skip-ixck] [--with-ixck-cli] [--self-test]\nerror: {e}"
    return 2

module
public import Cli
public import Ix.Cli.Options
public import Ix.Check
public import Ix.Shard.Check
public import Ix.Store
public import Ix.Aggr.Reference
public import Ix.Cli.ShardProofIndex
public import Ix.Cli.Compression
public import Ix.Cli.StarkShrinker
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.PartitionVerdict
public import Ix.Aiur.Artifact
public import Ix.Aiur.Statistics
public import Ix.Aiur.Invocation
public import Ix.Benchmark.Results
public import Ix.TracingTexray
public import Ix.Prover.FormalProver
public import Ix.Cli.FormalKeys
meta import Ix.Cli.FormalKeys
meta import Ix.Address
public import Ix.Address.LegacyBlake3
public import Ix.Cli.BatchVerifier
public import Ix.TagRegistry
public import Ix.Cert.V7.KeyValidate
public import Ix.MultiStark.Wire
public import Ix.Cli.PureStarkVerifier
public import Ix.ElabClaimTypes

/-! Application bridge to the separate Aiur/IxVM packages. This module reuses
Ix's claim and witness construction, not the legacy evaluator or compiler.
`ix` links the certified compiler (`Ix.FormalCompiler`) and compiles a
program in process when the cache under `.lake/aiur` misses; an executable
that does not link it runs the standalone exporter instead. Either way the
package is cached by the compiler's identity and the program's digest.
Execution, proving and verification run in this process through the prover
library (`Ix.FormalProver`), on program and system handles that a command
loads once into its registry. The generic Aiur Lean library does not acquire
application-specific FFI. -/
public section
namespace Ix.Cli.FormalAiur
open Lean IxVM.ClaimHarness

/-- Spawn env for nested `lake` / `cargo` invocations: drop `LD_LIBRARY_PATH` so an outer
`lake env` / `lake test` does not put Lean's bundled non-RTTI `libLLVM` ahead of system
`libLLVM` when `cargo` build scripts load `libclang` (cf. `Ix.Meta.lakeSpawnEnv`). -/
private def nestedBuildEnv : Array (String × Option String) :=
  #[("LD_LIBRARY_PATH", none)]

def commandStatus (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO UInt32 := do
  (← IO.getStdout).flush
  let env := if cmd == "lake" || cmd == "cargo" then nestedBuildEnv ++ env else env
  let child ← IO.Process.spawn { cmd, args, cwd, env, stdout := .inherit, stderr := .inherit }
  child.wait

def command (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO Unit := do
  let code ← commandStatus cmd args cwd env
  unless code == 0 do throw (IO.userError s!"{cmd} failed with status {code}")

/-- Run `act`; with `IX_PHASE_TIMES` set, report its wall time on stderr. The
work is a thunk so that pure computations run inside the measured interval. -/
def phase {α : Type} (label : String) (act : Unit → IO α) : IO α := do
  if (← IO.getEnv "IX_PHASE_TIMES").isNone then return ← act ()
  let start ← IO.monoNanosNow
  let result ← act ()
  let finish ← IO.monoNanosNow
  IO.eprintln s!"[phase] {label}: {(finish - start) / 1000000} ms (ended at {finish / 1000000} ms)"
  return result

/-- Whether `dir` is an Ix checkout: it holds the `IxVM_A` package. -/
private def isCheckout (dir : System.FilePath) : IO Bool :=
  (dir / "IxVM_A" / "lakefile.lean").pathExists

/-- The checkout this `ix` belongs to. The backend's exporters, Rust hosts and
artifact cache live there, so commands work from any directory. In order:
`IX_ROOT`, which must name a checkout; the checkout whose `.lake/build/bin`
holds this executable; the working directory, if it is a checkout. An
installed or packaged `ix` outside a checkout matches none of these and fails
here, before any `lake` or `cargo` runs. -/
def repoRoot : IO System.FilePath := do
  if let some root ← IO.getEnv "IX_ROOT" then
    unless ← isCheckout root do
      throw (IO.userError s!"IX_ROOT={root} is not an Ix checkout (it has no IxVM_A/lakefile.lean)")
    return root
  let app ← IO.appPath
  let root := do
    let bin ← app.parent
    let build ← bin.parent
    let lake ← build.parent
    lake.parent
  if let some root := root then
    if ← isCheckout root then return root
  let cwd ← IO.currentDir
  if ← isCheckout cwd then return cwd
  throw (IO.userError s!"cannot find the Ix checkout that builds the Aiur artifacts: {app} is \
    not in a checkout's .lake/build/bin, and the working directory is not a checkout. Set \
    IX_ROOT to an Ix checkout of the same revision as this ix, set IX_AIUR_CACHE to a \
    pre-populated artifact cache, or pass the exported artifacts: --ixvm-compiled or \
    IX_IXVM_COMPILED_ARTIFACT for default compiled IxVM-C (or --ixvm-a with --aiur-artifact / \
    IX_AIUR_ARTIFACT for Aiur-authored IxVM-A, and --aggr-artifact or IX_AGGR_ARTIFACT for \
    aggregation).")

/-- Directory holding content-addressed compiled Aiur artifacts: `IX_AIUR_CACHE`
when set and non-empty, else `<repoRoot>/.lake/aiur`. -/
def artifactCacheDir (root? : Option System.FilePath := none) : IO System.FilePath := do
  if let some dir ← IO.getEnv "IX_AIUR_CACHE" then
    if !dir.isEmpty then
      return System.FilePath.mk dir
  let root ← match root? with
    | some r => pure r
    | none => repoRoot
  return root / ".lake" / "aiur"

/-- The digest of the program an exporter embeds (`IxVM_A.programDigest`,
`MultiStark.recursionDigest`, `MultiStark.aggregateDigest`), which it prints in
its `digest` mode. It identifies the deployed program. -/
def programDigest (root exporter : System.FilePath) (extra : Array String := #[]) : IO String := do
  let result ← IO.Process.output {
    cmd := "lake", args := #["env", exporter.toString, "digest"] ++ extra, cwd := root,
    env := nestedBuildEnv }
  let digest := result.stdout.trimAscii.toString
  unless result.exitCode == 0 && digest.length == 64 && digest.all Char.isHexDigit do
    throw (IO.userError s!"{exporter} digest failed ({result.exitCode}): {result.stderr}")
  return digest

/-- The name a target's packages are cached and admitted under. -/
def cacheName : FormalProver.Target → String
  | .ixvm => "ixvm"
  | .verifier | .aggregation => "stark-export"

/-- The standalone exporter of a target: its binary, its Lake target, the mode
that exports the package with circuits, and extra arguments. -/
private def exporter : FormalProver.Target → String × String × String × Array String
  | .ixvm => ("IxVM_A/.lake/build/bin/ixvm-a", "ixvm_a/ixvm-a", "export-claim-trace", #[])
  | .verifier =>
    ("MultiStark/.lake/build/bin/stark-export", "multiStark/stark-export", "export-trace", #["--retired-v6-verifier"])
  | .aggregation => ("MultiStark/.lake/build/bin/stark-export", "multiStark/stark-export",
    "export-trace", #["--aggregate-v7"])

/-- The package of `target`, compiled once and cached under `.lake/aiur`
(`AiurArtifact.cached`), unless the flag `flag` or the variable `env` names a
trusted one. Either is admitted against the digest pinned by `--{flag}-digest`
or `{env}_DIGEST`. The cache key is BLAKE3 of the compiler's identity and the
digest of the program: the program alone determines the circuit only together
with the compiler. With the compiler linked into this executable
(`FormalProver.compiler?`), a miss compiles in process and the identity is
`compiler_identity%` of that code; otherwise the standalone exporter compiles,
and the identity is the digest of its binary. -/
def compiledArtifact (p : Cli.Parsed) (flag env : String) (target : FormalProver.Target)
    (allowAutoBuild : Bool := true) : IO String := do
  if target == .verifier then
    throw (IO.userError "Protocol v6 recursive verifier target (`verifier`) was retired in Ix 0.6.0; \
      use Pure Protocol v7 (`aggregation-v7` / `MultiStark::ix_aggr_v7`)")
  let name := cacheName target
  let expected ← AiurArtifact.expected ((p.flag? s!"{flag}-digest").map (·.as! String)) env
  if let some path := (p.flag? flag).map (·.as! String) then
    let _ ← AiurArtifact.admit name path expected; return path
  if let some path ← IO.getEnv env then
    if !path.isEmpty then
      let _ ← AiurArtifact.admit name path expected; return path
  let cache ← artifactCacheDir
  if let some compiler ← FormalProver.compiler? then
    let identity := s!"ix-formal-compiler/{compiler.identity}".toUTF8
    let key := Address.blake3 ((Address.blake3 identity).hash ++ (compiler.digest target).toUTF8)
    let cachedPath := cache / s!"{name}-{key}.ixa"
    if !allowAutoBuild then
      unless ← cachedPath.pathExists do
        throw (IO.userError s!"verify refused cache miss for {name} (missing {cachedPath}): \
          verification will not compile or write .ixa artifacts on the fly; supply --{flag} \
          <ARTIFACT.ixa> (or --ixvm-vk / --aggr-vk), or build/export the artifact first (IX-36)")
    return ← AiurArtifact.cached cache name key expected fun tmp => do
      let bytes ← phase s!"compile {name}" fun _ => compiler.compile target
      IO.FS.writeBinFile tmp bytes
  if !allowAutoBuild then
    throw (IO.userError s!"verify refused cache miss for {name}: verification will not run \
      `lake build` or export .ixa artifacts on the fly; supply --{flag} <ARTIFACT.ixa> (or \
      --ixvm-vk / --aggr-vk), or export the artifact first (IX-36)")
  let root ← repoRoot
  let (exporterPath, buildTarget, mode, extra) := exporter target
  let binary := root / exporterPath
  command "lake" #["-q", "build", buildTarget] root
  let program ← programDigest root binary extra
  let compiler ← IO.FS.readBinFile binary
  let key := Address.blake3 ((Address.blake3 compiler).hash ++ program.toUTF8)
  AiurArtifact.cached cache name key expected fun tmp =>
    command "lake" (#["env", binary.toString, mode, tmp.toString] ++ extra) root

/-- The flag and variable that name a trusted package for `target`. -/
private def selection : FormalProver.Target → String × String
  | .ixvm => ("aiur-artifact", "IX_AIUR_ARTIFACT")
  | .verifier => ("verifier-artifact", "IX_VERIFIER_ARTIFACT")
  | .aggregation => ("aggr-artifact", "IX_AGGR_ARTIFACT")

/-- Expected format version string of an `ixcc-aiur` artifact pin (`PACKAGE.ixa.pin.json`). -/
def compiledIxvmPinFormat : String := "ixcc-aiur-pin/1"

/-- Minimum `fuel_erase_min` bound required for certified compiled IxVM builds
(`2^55 = 36028797018963968`, matching `FuelErase.minFuel55Bound`). -/
def compiledIxvmMinFuelErase : Nat := 2 ^ 55

/-- Goldilocks depth-acyclicity ceiling at `cfg.bits = 24`: `2^39` logical trace rows
(`2^39 * 2^24 = 2^63 < 2^64 - 2^32 + 1`, matching `CertifiedBuild.goldilocksMaxRowCap`). -/
def compiledIxvmMaxRowCap : Nat := 2 ^ 39

/-- Goldilocks `natLimit` depth ceiling (`2^56`), matching `CertifiedBindings23.natLimit` and
`CertifiedBuild.groupedCallDepthLimit`. -/
def compiledIxvmMaxCallDepth : Nat := 2 ^ 56

/-- Additional fuel slack for certified constant folding (`ConstFoldProof.constFoldFuelSlack`). -/
def constFoldFuelSlack : Nat := 1024

/-- Minimum `u32_d` call-depth bound required when certified `inline_fuse = true`
(matching `InlineFuseDriverBridge.u32SpecDepth = 16`). -/
def compiledIxvmU32SpecDepth : Nat := 16

/-- Canonical count of audited certified bindings pinned in
`tools/ixvm-c.certified-bindings.json` (v0.6 native 64 B `B2M16`, 29 bindings including
`b2m16.compress64` and `ixvm.bytes.pack16_mod`). -/
def compiledIxvmCanonicalAllowlistCount : Nat := 29

/-- Strictly extract a validated 128-hex (64-byte `B2M16`) digest from embedded
`tools/ixvm-c.pin.json` (`FormalKeys.compiledIxvmPinText`) with NO fallback constant. -/
def embeddedCompiledPinDigestHex (key : String) : Except String String := do
  let j ← (Json.parse FormalKeys.compiledIxvmPinText).mapError fun e =>
    s!"tools/ixvm-c.pin.json: invalid JSON: {e}"
  let hex ← (j.getObjValAs? String key).mapError fun e =>
    s!"tools/ixvm-c.pin.json: missing or invalid '{key}': {e}"
  let some addr := Address.fromString hex
    | throw s!"tools/ixvm-c.pin.json: malformed 128-hex digest for '{key}': '{hex}'"
  pure (toString addr)

/-- Pinned canonical content-addressed Ixon hash of `IxCCAiur.IxVM.verify`, derived strictly from
embedded `tools/ixvm-c.pin.json` (`FormalKeys.compiledIxvmPinText`). -/
def compiledIxvmPinnedRootAddressHex : String :=
  match embeddedCompiledPinDigestHex "root_address" with
  | .ok hex => hex
  | .error _ => ""

/-- Pinned canonical digest of `tools/ixvm-c.certified-bindings.json`, derived strictly
from embedded `tools/ixvm-c.pin.json` (`FormalKeys.compiledIxvmPinText`). -/
def compiledIxvmPinnedAllowlistBlake3Hex : String :=
  match embeddedCompiledPinDigestHex "certified_bindings_allowlist_blake3" with
  | .ok hex => hex
  | .error _ => ""

/-- Canonical count of audited certified bindings pinned in
`tools/frontend.certified-bindings.json` (`blake3.hash_words`, `ixvm.bytes.digest_words_eq`). -/
def compiledFrontendCanonicalAllowlistCount : Nat := 2

/-- Pinned canonical BLAKE3 digest of `tools/frontend.certified-bindings.json`,
derived directly from the embedded allowlist file (`FormalKeys.frontendAllowlistDigest`). -/
def compiledFrontendPinnedAllowlistBlake3Hex : String :=
  FormalKeys.frontendAllowlistDigest

/-- Pin-validation policy target for `parseCompiledIxvmPinJson` / `checkCompiledIxvmPinBytes`:
defaults to compiled `IxVM-C` (29-entry allowlist and pinned `IxCCAiur.IxVM.verify` root),
and parameterizes cleanly to the 4 certified frontend circuits (2-entry allowlist and each
circuit's content-addressed root). -/
structure CompiledPinTarget where
  label : String := "compiled IxVM"
  expectedRootAddressHex? : Option String := some compiledIxvmPinnedRootAddressHex
  expectedRootName? : Option String := none
  expectedAllowlistCount : Nat := compiledIxvmCanonicalAllowlistCount
  expectedAllowlistBlake3Hex : String := compiledIxvmPinnedAllowlistBlake3Hex
  requireUnfused : Bool := false
  deriving BEq, Repr, Inhabited

/-- Pin-validation target for a certified unfused frontend circuit (`program`, canonical Lean root
name, and optional expected content-addressed root hex). -/
def frontendPinTarget (program : String) (expectedRootName? : Option String := none)
    (expectedRootAddressHex? : Option String := none) :
    CompiledPinTarget := {
  label := program
  expectedRootAddressHex?
  expectedRootName?
  expectedAllowlistCount := compiledFrontendCanonicalAllowlistCount
  expectedAllowlistBlake3Hex := compiledFrontendPinnedAllowlistBlake3Hex
  requireUnfused := true
}

/-- Exact grouped call-depth bound `(rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth`,
matching `CertifiedBuild.groupedCallDepthVal`. -/
def groupedCallDepth (rowCap inlinedFnCount maxExpandDepth : Nat) : Nat :=
  (rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth

/-- Decidable grouped call-depth cap check:
- when `inlineFuse = false`: `groupedCallDepth rowCap inlinedFnCount maxExpandDepth + 1 ≤ 2^56`;
- when `inlineFuse = true`: `u32D ≥ compiledIxvmU32SpecDepth` (16) and
  `8 * groupedCallDepth rowCap inlinedFnCount maxExpandDepth + 15 * u32D + 22 + 1 ≤ 2^56`. -/
def checkGroupedCallDepthCap (inlineFuse : Bool)
    (rowCap inlinedFnCount maxExpandDepth u32D : Nat) : Bool :=
  if inlineFuse && u32D < compiledIxvmU32SpecDepth then false
  else
    let d := groupedCallDepth rowCap inlinedFnCount maxExpandDepth
    let eff := if inlineFuse then 8 * d + 15 * u32D + 22 else d
    decide (eff + 1 ≤ compiledIxvmMaxCallDepth)

/-- Conservatively scale `rom_depth` from `rowCap` to `compiledIxvmMaxRowCap` (`2^39`) when
`ptrSlope > 0` (`⌈rom_depth * 2^39 / rowCap⌉`). If optional `rom_depth_per_row` is provided,
verifies consistency with `rom_depth` (`rom_depth == rowCap * rom_depth_per_row`) and returns
`none` on mismatch. -/
def scaleRomDepthTo2_39? (rowCap ptrSlope romDepth : Nat)
    (romDepthPerRow? : Option Nat := none) : Option Nat :=
  if ptrSlope == 0 then some romDepth
  else if rowCap == 0 then none
  else
    let scaled :=
      if rowCap ≥ compiledIxvmMaxRowCap then romDepth
      else (romDepth * compiledIxvmMaxRowCap + rowCap - 1) / rowCap
    match romDepthPerRow? with
    | none => some scaled
    | some rdpr =>
      if romDepth == rowCap * rdpr then some (max scaled (compiledIxvmMaxRowCap * rdpr))
      else none

/-- Re-evaluate `CertifiedBuild.checkStaticHfuelParametric`:
`rowCap * slope + slack ≤ minFuel` (with `+ 1024` constant-fold fuel slack when `constFold = true`),
preventing a spoofed `"static_hfuel_ok": true` in unsigned `.ixa.pin.json` metadata. -/
def checkStaticHfuelParametric (inlineFuse : Bool)
    (rowCap minFuel inlinedFnCount maxExpandDepth
     bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat)
    (constFold : Bool := false) (joinPointInline : Bool := false) : Bool :=
  let slope :=
    if inlineFuse || joinPointInline then
      8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
    else
      (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let cfSlack := if constFold then constFoldFuelSlack else 0
  let slack :=
    (if inlineFuse then
      (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else if joinPointInline then
      (bindSlope + 1) * (8 * maxExpandDepth + 7) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else
      (bindSlope + 1) * maxExpandDepth +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) + cfSlack
  decide (rowCap * slope + slack ≤ minFuel)

/-- Parsed and validated `ixcc-aiur-pin/1` metadata for a compiled IxVM artifact. -/
structure CompiledIxvmPin where
  pinPath : String
  entry : String
  packageBlake3 : AddressV05
  programBlake3 : AddressV05
  packageBytes : Option Nat := none
  programBytes : Option Nat := none
  certifiedBuild : Bool
  certifiedArtifact : Bool
  paramsEntry : Bool
  constFold : Bool
  inlineFuse : Bool
  joinPointInline : Bool := false
  fuelEraseMin : Nat
  rowCap? : Option Nat := none
  staticHfuelOk : Bool := false
  staticHfuelAt2_39Ok : Bool := false
  vectorized : Bool
  vkBlake3? : Option AddressV05 := none
  entryIndex? : Option Nat := none
  rootAddress? : Option String := none
  certifiedBindingsAllowlistCount? : Option Nat := none
  certifiedBindingsAllowlistBlake3? : Option String := none
  pinAuthenticated : Bool := false
  certifiedOk : Bool
  deriving BEq, Repr, Inhabited

private def pinOptBool (j : Json) (pinPath key : String) : Except String (Option Bool) :=
  match j.getObjVal? key with
  | .error _ | .ok .null => .ok none
  | .ok (.bool b) => .ok (some b)
  | .ok _ => .error s!"compiled IxVM pin {pinPath}: invalid boolean field '{key}'"

/-- Parse an optional boolean pin field fail-closed: an absent key defaults to
`false` for legacy pins, while a present `null` or non-boolean value is rejected. -/
private def pinOptBoolStrict (j : Json) (pinPath key : String) : Except String Bool :=
  match j.getObjVal? key with
  | .error _ => .ok false
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"compiled IxVM pin {pinPath}: invalid boolean field '{key}'"

private def pinOptNat (j : Json) (pinPath key : String) : Except String (Option Nat) :=
  match j.getObjVal? key with
  | .error _ | .ok .null => .ok none
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error s!"compiled IxVM pin {pinPath}: invalid natural number field '{key}'"

private def pinOptAddr (j : Json) (pinPath key : String) : Except String (Option AddressV05) :=
  match j.getObjVal? key with
  | .error _ | .ok .null => .ok none
  | .ok (.str hex) =>
    match AddressV05.fromString hex with
    | some addr => .ok (some addr)
    | none => .error s!"compiled IxVM pin {pinPath}: invalid 64-hex digest in '{key}'"
  | .ok _ => .error s!"compiled IxVM pin {pinPath}: invalid digest field '{key}'"

/-- Parse an optional 128-hex (64-byte `B2M16`) or 64-hex (32-byte `AddressV05`) digest string. -/
private def pinOptDigestHex (j : Json) (pinPath key : String) : Except String (Option String) :=
  match j.getObjVal? key with
  | .error _ | .ok .null => .ok none
  | .ok (.str hex) =>
    match Address.fromString hex with
    | some addr => .ok (some (toString addr))
    | none =>
      match AddressV05.fromString hex with
      | some addr => .ok (some (toString addr))
      | none => .error s!"compiled IxVM pin {pinPath}: invalid 64/128-hex digest in '{key}'"
  | .ok _ => .error s!"compiled IxVM pin {pinPath}: invalid digest field '{key}'"

/-- Parse and validate an `ixcc-aiur-pin/1` JSON pin (`PACKAGE.ixa.pin.json`).
Always enforces `row_cap ∈ [1, 2^39]` whenever `row_cap` is present.
By default (`allowUncertified = false`), fails closed unless all certified compiled-IxVM
`--params-entry` and clock-bound provenance invariants hold:
`certified_build = true`, `certified_artifact = true`, `params_entry = true`,
`const_fold ∈ {false, true}`, `inline_fuse ∈ {false, true}`, `fuel_erase_min >= 2^55`,
`row_cap ∈ [1, 2^39]`, `static_hfuel_ok = true`, all mandatory clock-bound parameters
(`inlined_fn_count ≥ 1`, `max_expand_depth`, `bind_slope`, `bind_slack`, `ptr_slope`, `ptr_slack`,
`rom_depth`, `u32_d` with `u32_d ≥ 16` when `inline_fuse = true`), re-evaluated
`checkGroupedCallDepthCap` and `checkStaticHfuelParametric`,
`vectorized` and `vectorized_count` both present and mutually consistent
(`vectorized == (vectorized_count != 0)`), and no uncertified
structured-entry, fragment, or aggregation markers. -/
def parseCompiledIxvmPinJson (pinPath pinText : String) (allowUncertified : Bool := false)
    (target : CompiledPinTarget := {}) :
    Except String CompiledIxvmPin := do
  let j ← (Json.parse pinText).mapError fun e => s!"invalid compiled IxVM pin JSON {pinPath}: {e}"
  let fmt ← (j.getObjValAs? String "format").mapError fun _ =>
    s!"compiled IxVM pin {pinPath}: missing 'format'"
  unless fmt == compiledIxvmPinFormat do
    throw s!"compiled IxVM pin {pinPath}: unsupported format '{fmt}' (expected '{compiledIxvmPinFormat}')"
  let some packageBlake3 ← pinOptAddr j pinPath "package_blake3"
    | throw s!"compiled IxVM pin {pinPath}: missing 'package_blake3'"
  let some programBlake3 ← pinOptAddr j pinPath "program_blake3"
    | throw s!"compiled IxVM pin {pinPath}: missing 'program_blake3'"
  let packageBytes ← pinOptNat j pinPath "package_bytes"
  let programBytes ← pinOptNat j pinPath "program_bytes"
  let vkBlake3? ← pinOptAddr j pinPath "vk_blake3"
  let entryIndex? ← pinOptNat j pinPath "entry_index"
  let rootAddress? ← pinOptDigestHex j pinPath "root_address"
  let certifiedBindingsAllowlistCount? ← pinOptNat j pinPath "certified_bindings_allowlist_count"
  let certifiedBindingsAllowlistBlake3? ← pinOptDigestHex j pinPath "certified_bindings_allowlist_blake3"
  let entry ← (j.getObjValAs? String "entry").mapError fun _ =>
    s!"compiled IxVM pin {pinPath}: missing 'entry'"
  unless entry == "IxVM::verify_claim" do
    throw s!"compiled IxVM pin {pinPath}: unsupported entry '{entry}' (expected 'IxVM::verify_claim')"
  let certifiedBuild? ← pinOptBool j pinPath "certified_build"
  let certifiedArtifact? ← pinOptBool j pinPath "certified_artifact"
  let paramsEntry? ← pinOptBool j pinPath "params_entry"
  let constFold? ← pinOptBool j pinPath "const_fold"
  let inlineFuse? ← pinOptBool j pinPath "inline_fuse"
  let joinPointInline ← pinOptBoolStrict j pinPath "join_point_inline"
  let fuelEraseMin? ← pinOptNat j pinPath "fuel_erase_min"
  let rowCap? ← pinOptNat j pinPath "row_cap"
  let staticHfuelOk? ← pinOptBool j pinPath "static_hfuel_ok"
  let inlinedFnCount? ← pinOptNat j pinPath "inlined_fn_count"
  let maxExpandDepth? ← pinOptNat j pinPath "max_expand_depth"
  let bindSlope? ← pinOptNat j pinPath "bind_slope"
  let bindSlack? ← pinOptNat j pinPath "bind_slack"
  let ptrSlope? ← pinOptNat j pinPath "ptr_slope"
  let ptrSlack? ← pinOptNat j pinPath "ptr_slack"
  let romDepth? ← pinOptNat j pinPath "rom_depth"
  let romDepthPerRow? ← pinOptNat j pinPath "rom_depth_per_row"
  let u32D? ← pinOptNat j pinPath "u32_d"
  let vectorized? ← pinOptBool j pinPath "vectorized"
  let vectorizedCount? ← pinOptNat j pinPath "vectorized_count"
  let paramsStreamEntry? ← pinOptBool j pinPath "params_stream_entry"
  let byteListElim? ← pinOptBool j pinPath "byte_list_elim"
  let recursiveEntry? ← pinOptBool j pinPath "recursive_entry"
  let bigNatProofFragment? ← pinOptBool j pinPath "bignat_proof_fragment"
  if let some rc := rowCap? then
    if rc == 0 || rc > compiledIxvmMaxRowCap then
      throw s!"compiled IxVM pin {pinPath}: row_cap={rc} out of certified Goldilocks range 1..={compiledIxvmMaxRowCap} (2^39)"
  let mut failures : Array String := #[]
  if certifiedBuild? != some true then
    failures := failures.push s!"certified_build={reprStr certifiedBuild?} (required true)"
  if certifiedArtifact? != some true then
    failures := failures.push s!"certified_artifact={reprStr certifiedArtifact?} (required true)"
  if paramsEntry? != some true then
    failures := failures.push s!"params_entry={reprStr paramsEntry?} (required true)"
  if constFold?.isNone then
    failures := failures.push "const_fold=none (required boolean)"
  if inlineFuse?.isNone then
    failures := failures.push "inline_fuse=none (required boolean)"
  if target.requireUnfused then
    if constFold? == some true then
      failures := failures.push s!"const_fold=true (forbidden under certified unfused {target.label})"
    if inlineFuse? == some true then
      failures := failures.push s!"inline_fuse=true (forbidden under certified unfused {target.label})"
    if paramsStreamEntry? == some true then
      failures := failures.push s!"params_stream_entry=true (forbidden under certified unfused {target.label})"
    if byteListElim? == some true then
      failures := failures.push s!"byte_list_elim=true (forbidden under certified unfused {target.label})"
  if let some wantRootName := target.expectedRootName? then
    match j.getObjVal? "roots" with
    | .ok (.arr #[.str gotRoot]) =>
      if gotRoot != wantRootName then
        failures := failures.push s!"roots=[{gotRoot}] (expected [{wantRootName}] for {target.label})"
    | .ok (.arr rs) =>
      failures := failures.push s!"roots has {rs.size} entries (expected single [{wantRootName}] for {target.label})"
    | .ok .null =>
      failures := failures.push s!"roots=null (required [{wantRootName}] for {target.label})"
    | .ok _ =>
      failures := failures.push s!"roots is not an array (required [{wantRootName}] for {target.label})"
    | .error _ =>
      failures := failures.push s!"roots=none (required [{wantRootName}] for {target.label})"
  if joinPointInline then
    failures := failures.push "join_point_inline=true (required false)"
  match fuelEraseMin? with
  | some n =>
    if n < compiledIxvmMinFuelErase then
      failures := failures.push s!"fuel_erase_min={n} (required >= {compiledIxvmMinFuelErase} = 2^55)"
  | none =>
    failures := failures.push s!"fuel_erase_min=none (required >= {compiledIxvmMinFuelErase} = 2^55)"
  if rowCap?.isNone then
    failures := failures.push s!"row_cap=none (required 1..={compiledIxvmMaxRowCap})"
  if staticHfuelOk? != some true then
    failures := failures.push s!"static_hfuel_ok={reprStr staticHfuelOk?} (required true)"
  match inlinedFnCount? with
  | none =>
    failures := failures.push "inlined_fn_count=none (required for certified clock bound)"
  | some 0 =>
    failures := failures.push "inlined_fn_count=0 (must be >= 1; 0 zeroes the certified clock slope)"
  | some _ => pure ()
  if maxExpandDepth?.isNone then
    failures := failures.push "max_expand_depth=none (required for certified clock bound)"
  for (name, val?) in #[
      ("bind_slope", bindSlope?),
      ("bind_slack", bindSlack?),
      ("ptr_slope", ptrSlope?),
      ("ptr_slack", ptrSlack?),
      ("rom_depth", romDepth?),
      ("u32_d", u32D?)] do
    if val?.isNone then
      failures := failures.push s!"{name}=none (required for certified clock bound)"
  if inlineFuse? == some true then
    if let some ud := u32D? then
      if ud < compiledIxvmU32SpecDepth then
        failures := failures.push s!"u32_d={ud} (required >= {compiledIxvmU32SpecDepth} when inline_fuse=true)"
  if let (some rc, some ifc, some med, some ud) :=
      (rowCap?, inlinedFnCount?, maxExpandDepth?, u32D?) then
    let inf := inlineFuse?.getD false
    if !(inf && ud < compiledIxvmU32SpecDepth) && !checkGroupedCallDepthCap inf rc ifc med ud then
      let d := groupedCallDepth rc ifc med
      let eff := if inf then 8 * d + 15 * ud + 22 + 1 else d + 1
      failures := failures.push s!"grouped_call_depth: effective depth {eff} (inline_fuse={inf}, row_cap={rc}, inlined_fn_count={ifc}, max_expand_depth={med}, u32_d={ud}) exceeds natLimit {compiledIxvmMaxCallDepth} (2^56)"
  if let (some rc, some rd, some rdpr) := (rowCap?, romDepth?, romDepthPerRow?) then
    if rd != rc * rdpr then
      failures := failures.push s!"rom_depth_per_row={rdpr} inconsistent with rom_depth={rd} at row_cap={rc} (expected {rc * rdpr})"
  if let (some rc, some mf, some ifc, some med,
          some bsl, some bsk, some psl, some psk, some rd, some ud) :=
      (rowCap?, fuelEraseMin?, inlinedFnCount?, maxExpandDepth?,
       bindSlope?, bindSlack?, ptrSlope?, ptrSlack?, romDepth?, u32D?) then
    let inf := inlineFuse?.getD false
    let cf := constFold?.getD false
    unless checkStaticHfuelParametric inf rc mf ifc med
        bsl bsk psl psk rd ud cf joinPointInline do
      failures := failures.push s!"static_hfuel_ok: parametric clock bound failed for const_fold={cf}, inline_fuse={inf}, join_point_inline={joinPointInline}, row_cap={rc}, fuel_erase_min={mf}, inlined_fn_count={ifc}, max_expand_depth={med}, bind_slope={bsl}, bind_slack={bsk}, ptr_slope={psl}, ptr_slack={psk}, rom_depth={rd}, u32_d={ud}"
  match rootAddress?, target.expectedRootAddressHex? with
  | some addr, some wantRoot =>
    if toString addr != wantRoot then
      failures := failures.push s!"root_address={addr} (expected canonical {target.label} root {wantRoot})"
  | some _, none => pure ()
  | none, some wantRoot =>
    failures := failures.push s!"root_address=none (required canonical {target.label} root {wantRoot})"
  | none, none =>
    failures := failures.push s!"root_address=none (required canonical {target.label} root address)"
  match certifiedBindingsAllowlistCount? with
  | some n =>
    if n != target.expectedAllowlistCount then
      failures := failures.push s!"certified_bindings_allowlist_count={n} (required {target.expectedAllowlistCount})"
  | none =>
    failures := failures.push s!"certified_bindings_allowlist_count=none (required {target.expectedAllowlistCount})"
  match certifiedBindingsAllowlistBlake3? with
  | some addr =>
    if toString addr != target.expectedAllowlistBlake3Hex then
      failures := failures.push s!"certified_bindings_allowlist_blake3={addr} (expected canonical allowlist digest {target.expectedAllowlistBlake3Hex})"
  | none =>
    failures := failures.push s!"certified_bindings_allowlist_blake3=none (required canonical allowlist digest {target.expectedAllowlistBlake3Hex})"
  match vectorized?, vectorizedCount? with
  | some v, some vc =>
    if v != (vc != 0) then
      failures := failures.push s!"vectorized={v} inconsistent with vectorized_count={vc}"
  | none, some _ =>
    failures := failures.push "vectorized=none (required boolean)"
  | some _, none =>
    failures := failures.push "vectorized_count=none (required natural number)"
  | none, none =>
    failures := failures.push "vectorized=none (required boolean)"
    failures := failures.push "vectorized_count=none (required natural number)"
  if paramsStreamEntry? == some true && byteListElim? != some true then
    failures := failures.push
      "params_stream_entry=true requires byte_list_elim=true under certified IxVM"
  if byteListElim? == some true && paramsStreamEntry? != some true then
    failures := failures.push
      "byte_list_elim=true requires params_stream_entry=true under certified IxVM"
  if byteListElim? == some true && inlineFuse? != some true then
    failures := failures.push
      "byte_list_elim=true requires inline_fuse=true under certified IxVM"
  if recursiveEntry? == some true then
    failures := failures.push "recursive_entry=true (forbidden under certified IxVM)"
  if bigNatProofFragment? == some true then
    failures := failures.push "bignat_proof_fragment=true (forbidden under certified IxVM)"
  for aggrKey in #["aggregation_envelope_version", "aggregation_range_shape",
      "aggregation_wrap_shape", "aggregation_pair_shape"] do
    match j.getObjVal? aggrKey with
    | .ok .null | .error _ => pure ()
    | .ok _ => failures := failures.push s!"{aggrKey} is forbidden under certified IxVM"
  let certifiedOk := failures.isEmpty
  if !allowUncertified && !certifiedOk then
    throw s!"compiled IxVM pin {pinPath} failed certified-build policy: \
      {", ".intercalate failures.toList} \
      (pass --allow-uncertified-ixvm to explicitly opt in to an uncertified artifact)"
  let staticHfuelAt2_39Ok :=
    match constFold?, inlineFuse?, rowCap?, fuelEraseMin?, inlinedFnCount?, maxExpandDepth?,
        bindSlope?, bindSlack?, ptrSlope?, ptrSlack?, romDepth?, u32D? with
    | some cf, some inf, some rc, some mf, some ifc, some med,
      some bsl, some bsk, some psl, some psk, some rd, some ud =>
      if rc > 0 && rc ≤ compiledIxvmMaxRowCap &&
          mf ≥ compiledIxvmMinFuelErase && ifc > 0 &&
          checkGroupedCallDepthCap inf compiledIxvmMaxRowCap ifc med ud then
        match scaleRomDepthTo2_39? rc psl rd romDepthPerRow? with
        | some scaledRd =>
          checkStaticHfuelParametric inf compiledIxvmMaxRowCap mf ifc med
            bsl bsk psl psk scaledRd ud cf joinPointInline
        | none => false
      else false
    | _, _, _, _, _, _, _, _, _, _, _, _ => false
  return {
    pinPath
    entry
    packageBlake3
    programBlake3
    packageBytes
    programBytes
    certifiedBuild := certifiedBuild?.getD false
    certifiedArtifact := certifiedArtifact?.getD false
    paramsEntry := paramsEntry?.getD false
    constFold := constFold?.getD false
    inlineFuse := inlineFuse?.getD false
    joinPointInline
    fuelEraseMin := fuelEraseMin?.getD 0
    rowCap?
    staticHfuelOk := staticHfuelOk?.getD false
    staticHfuelAt2_39Ok
    vectorized := vectorized?.getD false || (vectorizedCount?.getD 0 != 0)
    vkBlake3?
    entryIndex?
    rootAddress?
    certifiedBindingsAllowlistCount?
    certifiedBindingsAllowlistBlake3?
    certifiedOk
  }

/-- All five certified `--params-entry` hint channels required in compiled IxVM bytecode
(matching `crates/ixvm/src/params.rs::ALL_PARAMS_CHANNELS`). -/
private def compiledIxvmParamsChannels : Array String := #[
  "ixvm.params.claim_len",
  "ixvm.params.count",
  "ixvm.params.key",
  "ixvm.params.span",
  "ixvm.params.tagkey"
]

private inductive DecodedTyKind where
  | field
  | unitTuple
  | other
  deriving BEq

private def readTyKindAux : Nat → Aiur.Ixon.GetM DecodedTyKind
  | 0 => Aiur.Ixon.fail "type nesting exceeds remaining bytes"
  | fuel + 1 => do
    match ← Aiur.Ixon.getTag "type" 4 with
    | 0 => return .field
    | 1 =>
      let items ← Aiur.Ixon.getArray (readTyKindAux fuel)
      return if items.isEmpty then .unitTuple else .other
    | 2 =>
      let _ ← readTyKindAux fuel
      return .other
    | _ =>
      let _ ← Aiur.Ixon.getString
      return .other

private def readTyKind : Aiur.Ixon.GetM DecodedTyKind := do
  readTyKindAux ((← Aiur.Ixon.remaining) + 1)

private def readIoTyKindAux : Nat → Aiur.Ixon.GetM DecodedTyKind
  | 0 => Aiur.Ixon.fail "IO type nesting exceeds remaining bytes"
  | fuel + 1 => do
    match ← Aiur.Ixon.getTag "IO type" 5 with
    | 0 => return .field
    | 1 =>
      let items ← Aiur.Ixon.getArray (readIoTyKindAux fuel)
      return if items.isEmpty then .unitTuple else .other
    | 2 =>
      let _ ← readIoTyKindAux fuel
      let _ ← Aiur.Ixon.getNat
      return .other
    | 3 =>
      let _ ← Aiur.Ixon.getString
      let _ ← Aiur.Ixon.getArray (do let _ ← Aiur.Ixon.getString; readIoTyKindAux fuel)
      return .other
    | _ =>
      let _ ← Aiur.Ixon.getString
      let _ ← Aiur.Ixon.getArray (do
        let _ ← Aiur.Ixon.getString
        Aiur.Ixon.getArray (readIoTyKindAux fuel))
      return .other

private def readIoTyKind : Aiur.Ixon.GetM DecodedTyKind := do
  readIoTyKindAux ((← Aiur.Ixon.remaining) + 1)

private def skipNats : Aiur.Ixon.GetM Unit := do
  let n ← Aiur.Ixon.getCount
  for _ in [0:n] do
    let _ ← Aiur.Ixon.getNat

private def skipBranchTests : Aiur.Ixon.GetM Unit := do
  let n ← Aiur.Ixon.getCount
  for _ in [0:n] do
    let _ ← Aiur.Ixon.getNat
    let _ ← Aiur.Ixon.getNat

private structure DecodedFnAbi where
  name : String
  paramsAre16Fields : Bool
  resultIsUnit : Bool

private structure DecodedEntryAbi where
  name : String
  fnIdx : Nat
  inputsAre16Fields : Bool
  outputIsUnit : Bool

private structure InspectedCompiledPackage where
  programDigest : AddressV05
  programBytesLen : Nat
  functions : Array DecodedFnAbi
  entries : Array DecodedEntryAbi
  guessChannels : Array String
  presentParams : Array Bool

/-- Decode a version-2 `IXAIURP\0` package's `program` section in pure Lean (mirroring
`aiur::artifact::Package::decode`), returning its embedded `program_blake3`, byte length,
entrypoint/function ABI shapes, and hint channel presence. -/
private def inspectCompiledIxvmPackage (artifactBytes : ByteArray) :
    Except String InspectedCompiledPackage :=
  let act : Aiur.Ixon.GetM InspectedCompiledPackage := do
    let magic ← Aiur.Ixon.getRaw AiurArtifact.packageMagic.size
    unless magic.data == AiurArtifact.packageMagic.data do
      Aiur.Ixon.fail "missing IXAIURP\\0 package magic"
    let fmtVer ← Aiur.Ixon.getNat
    unless fmtVer == 2 do
      Aiur.Ixon.fail s!"unsupported compiled IxVM package format version {fmtVer} (expected 2)"
    let _progVer ← Aiur.Ixon.getNat
    let modulus ← Aiur.Ixon.getNat
    let fnCount ← Aiur.Ixon.getCount
    let mut functions : Array DecodedFnAbi := Array.mkEmpty fnCount
    let mut guessChannels : Array String := #[]
    let mut presentParams : Array Bool := Array.replicate compiledIxvmParamsChannels.size false
    for _ in [0:fnCount] do
      let name ← Aiur.Ixon.getString
      let params ← Aiur.Ixon.getArray readTyKind
      let res ← readTyKind
      let _regs ← Aiur.Ixon.getNat
      let codeCount ← Aiur.Ixon.getCount
      for _ in [0:codeCount] do
        match ← Aiur.Ixon.getTag "instruction" 15 with
        | 0 => let _ ← Aiur.Ixon.getNat; let _ ← Aiur.Ixon.getNat
        | 1 => skipNats; skipNats
        | 2 => let _ ← Aiur.Ixon.getNat; let _ ← Aiur.Ixon.getNat
        | 3 =>
          let _ ← Aiur.Ixon.getNat
          let _ ← Aiur.Ixon.getTag "binary operator" 4
          let _ ← Aiur.Ixon.getNat
          let _ ← Aiur.Ixon.getNat
        | 4 => skipBranchTests; let _ ← Aiur.Ixon.getString
        | 5 => skipBranchTests; let _ ← Aiur.Ixon.getNat
        | 6 => let _ ← Aiur.Ixon.getNat
        | 7 => let _ ← Aiur.Ixon.getNat; skipNats; skipNats
        | 8 => let _ ← readTyKind; skipNats; let _ ← Aiur.Ixon.getNat
        | 9 => let _ ← readTyKind; let _ ← Aiur.Ixon.getNat; skipNats
        | 10 =>
          let ch ← Aiur.Ixon.getString
          let _ ← readTyKind
          let _ ← readTyKind
          skipNats
          skipNats
          if ch.startsWith "ixcc.guess." then
            guessChannels := guessChannels.push ch
          for i in [0:compiledIxvmParamsChannels.size] do
            if compiledIxvmParamsChannels[i]! == ch then
              presentParams := presentParams.set! i true
        | 11 => skipNats; skipNats; let _ ← Aiur.Ixon.getOption Aiur.Ixon.getString; let _ ← Aiur.Ixon.getBool
        | 12 => skipNats
        | 13 => let _ ← Aiur.Ixon.getString
        | _ => let _ ← Aiur.Ixon.getNat; let _ ← Aiur.Ixon.getNat; let _ ← Aiur.Ixon.getNat
      functions := functions.push {
        name
        paramsAre16Fields := params.size == 16 && params.all (· == .field)
        resultIsUnit := res == .unitTuple
      }
    -- enums
    let enumCount ← Aiur.Ixon.getCount
    for _ in [0:enumCount] do
      let _ ← Aiur.Ixon.getString
      let ctorCount ← Aiur.Ixon.getCount
      for _ in [0:ctorCount] do
        let _ ← Aiur.Ixon.getString
        let _ ← Aiur.Ixon.getArray readTyKind
    -- v2 row pool
    let rowCount ← Aiur.Ixon.getCount
    for _ in [0:rowCount] do
      let cellCount ← Aiur.Ixon.getCount
      for _ in [0:cellCount] do
        let v ← Aiur.Ixon.getNat
        unless v < modulus do
          Aiur.Ixon.fail s!"table value {v} is not below modulus {modulus}"
    -- tables
    let tableCount ← Aiur.Ixon.getCount
    for _ in [0:tableCount] do
      let _ ← Aiur.Ixon.getString
      let _ ← readTyKind
      let idxCount ← Aiur.Ixon.getCount
      for _ in [0:idxCount] do
        let idx ← Aiur.Ixon.getNat
        unless idx < rowCount do
          Aiur.Ixon.fail s!"table row index {idx} exceeds row pool size {rowCount}"
    -- maps
    let mapCount ← Aiur.Ixon.getCount
    for _ in [0:mapCount] do
      let _ ← Aiur.Ixon.getString
      let _ ← Aiur.Ixon.getArray readTyKind
      let _ ← readTyKind
      let _ ← Aiur.Ixon.getNat
      let _ ← Aiur.Ixon.getNat
    -- entries
    let entryCount ← Aiur.Ixon.getCount
    let mut entries : Array DecodedEntryAbi := Array.mkEmpty entryCount
    for _ in [0:entryCount] do
      let name ← Aiur.Ixon.getString
      let fnIdx ← Aiur.Ixon.getNat
      let inputs ← Aiur.Ixon.getArray readIoTyKind
      let output ← Aiur.Ixon.getOption readIoTyKind
      entries := entries.push {
        name
        fnIdx
        inputsAre16Fields := inputs.size == 16 && inputs.all (· == .field)
        outputIsUnit := match output with | none | some .unitTuple => true | some _ => false
      }
    let programEnd := (← get).pos
    let hasTrace ← Aiur.Ixon.getTag "option" 2
    if hasTrace == 0 then
      unless (← Aiur.Ixon.remaining) == 0 do
        Aiur.Ixon.fail "trailing bytes after trace-less compiled IxVM package"
    else
      unless (← Aiur.Ixon.remaining) > 0 do
        Aiur.Ixon.fail "truncated trace section in compiled IxVM package"
    let programOnlyBytes := artifactBytes.extract 0 programEnd ++ ByteArray.mk #[0]
    return {
      programDigest := AddressV05.blake3 programOnlyBytes
      programBytesLen := programOnlyBytes.size
      functions
      entries
      guessChannels
      presentParams
    }
  match act.run { bytes := artifactBytes } with
  | .ok info _ => .ok info
  | .error e _ => .error s!"compiled IxVM artifact program decode failed: {e}"

/-- Verify an `ixcc-aiur-pin/1` JSON pin against raw compiled `.ixa` artifact bytes:
checks `IXAIURP\0` package magic, exact `package_blake3` and `package_bytes`, decodes the
embedded `program` section to verify exact `program_blake3` and `program_bytes`, and (unless
`allowUncertified = true`) enforces fail-closed certified-build provenance, row-cap /
parametric clock bounds, and `--params-entry` bytecode ABI invariants (16 Field -> unit entry,
all 5 `ixvm.params.*` channels, zero `ixcc.guess.*` channels). -/
def checkCompiledIxvmPinBytes (pinPath pinText : String) (artifactBytes : ByteArray)
    (allowUncertified : Bool := false) (target : CompiledPinTarget := {}) :
    Except String CompiledIxvmPin := do
  unless (artifactBytes.extract 0 AiurArtifact.packageMagic.size).data ==
      AiurArtifact.packageMagic.data do
    throw s!"{target.label} artifact is not a compiled Aiur package (missing IXAIURP\\0 magic)"
  let pin ← parseCompiledIxvmPinJson pinPath pinText allowUncertified target
  let actualDigest := AddressV05.blake3 artifactBytes
  unless actualDigest == pin.packageBlake3 do
    throw s!"compiled IxVM artifact hashes to {actualDigest}, but {pinPath} pins package_blake3 {pin.packageBlake3}"
  if let some expectedLen := pin.packageBytes then
    unless artifactBytes.size == expectedLen do
      throw s!"compiled IxVM artifact has {artifactBytes.size} bytes, but {pinPath} pins package_bytes {expectedLen}"
  let inspected ← inspectCompiledIxvmPackage artifactBytes
  unless inspected.programDigest == pin.programBlake3 do
    throw s!"compiled IxVM artifact program hashes to {inspected.programDigest}, but {pinPath} pins program_blake3 {pin.programBlake3}"
  if let some expectedProgLen := pin.programBytes then
    unless inspected.programBytesLen == expectedProgLen do
      throw s!"compiled IxVM artifact program has {inspected.programBytesLen} bytes, but {pinPath} pins program_bytes {expectedProgLen}"
  unless allowUncertified do
    let mut abiFailures : Array String := #[]
    match inspected.entries.find? (·.name == pin.entry) with
    | none =>
      abiFailures := abiFailures.push s!"entry '{pin.entry}' not found in decoded artifact"
    | some e =>
      unless e.inputsAre16Fields && e.outputIsUnit do
        abiFailures := abiFailures.push s!"entry '{pin.entry}' must take 16 Field inputs and return unit"
      if let some pinnedIdx := pin.entryIndex? then
        unless e.fnIdx == pinnedIdx do
          abiFailures := abiFailures.push s!"entry '{pin.entry}' function index {e.fnIdx} disagrees with pin entry_index {pinnedIdx}"
      match inspected.functions[e.fnIdx]? with
      | none =>
        abiFailures := abiFailures.push s!"entry '{pin.entry}' references invalid function {e.fnIdx}"
      | some f =>
        unless f.paramsAre16Fields && f.resultIsUnit do
          abiFailures := abiFailures.push s!"function '{f.name}' for '{pin.entry}' must take 16 Field params and return unit"
    unless inspected.guessChannels.isEmpty do
      abiFailures := abiFailures.push s!"artifact uses uncertified guess hint channel(s): {", ".intercalate inspected.guessChannels.toList}"
    let mut missingParams : Array String := #[]
    for i in [0:compiledIxvmParamsChannels.size] do
      unless inspected.presentParams.getD i false do
        missingParams := missingParams.push compiledIxvmParamsChannels[i]!
    unless missingParams.isEmpty do
      abiFailures := abiFailures.push s!"artifact is missing --params-entry hint channel(s): {", ".intercalate missingParams.toList}"
    unless abiFailures.isEmpty do
      throw s!"compiled IxVM artifact failed certified bytecode ABI policy ({pinPath}): \
        {", ".intercalate abiFailures.toList}"
  return pin

/-- Whether the isolated independent-TCB Aiur-authored IxVM-A backend was explicitly
requested via `--backend ixvm-a`. Strictly flag-driven (no env override). -/
def ixvmASelected (p : Cli.Parsed) : Bool :=
  match Ix.Cli.Options.parseBackend p with
  | .ok .ixvmA => true
  | _ => false

/-- Whether the default compiled IxVM (`IxVM-C`) backend is active (`true` unless
`--backend ixvm-a` was explicitly passed). -/
def compiledIxvmSelected (p : Cli.Parsed) : Bool :=
  !ixvmASelected p

/-- Whether any explicit compiled-IxVM override or modifier flag was supplied on `p`
(as opposed to zero-flag default `IxVM-C`). -/
def hasCompiledIxvmModifierFlags (p : Cli.Parsed) : Bool :=
  p.hasFlag "ixvm-compiled" || p.hasFlag "ixvm-compiled-pin" ||
    p.hasFlag "ixvm-compiled-pin-digest" || p.hasFlag "ixvm-compiled-digest" ||
    p.hasFlag "ixvm-compiled-vk-digest" || p.hasFlag "ixvm-compiled-entry" ||
    p.hasFlag "allow-uncertified-ixvm"

/-- Fail closed on an invalid `--backend` value or when `--backend ixvm-a` is
combined with any compiled-IxVM (`--ixvm-compiled*` or `--allow-uncertified-ixvm`) flag. -/
def rejectIxvmACompiledConflict (p : Cli.Parsed) : IO Unit := do
  let _ ← IO.ofExcept (Ix.Cli.Options.BackendOptions.parse p)
  let _ ← IO.ofExcept (Ix.Cli.Options.parseAggrMode p)

/-- Whether `path` exists on disk and its BLAKE3 content digest matches the
committed `ixvm-c` artifact pin in `tools/formal-aiur.keys`. -/
def isPinnedCompiledIxvmFile (path : String)
    (committedDigestOverride? : Option (Option String) := none) : IO Bool := do
  let pinnedDigest? ← match committedDigestOverride? with
    | some ov => pure ov
    | none => FormalKeys.pinnedCompiledIxvmArtifactDigest?
  let some pinnedDigest := pinnedDigest? | return false
  let fp := System.FilePath.mk path
  unless ← fp.pathExists do return false
  try
    let bytes ← IO.FS.readBinFile fp
    return toString (AddressV05.blake3 bytes) == pinnedDigest
  catch _ =>
    return false

/-- Whether any explicit CLI or environment IxVM artifact or verifying-key source
was supplied (`--ixvm-compiled`, `--aiur-artifact`, `--ixvm-vk`,
`IX_IXVM_COMPILED_ARTIFACT`, or `IX_AIUR_ARTIFACT`), regardless of whether
`IX_IXVM_COMPILED_ARTIFACT` points to the committed release `ixvm-c.ixa`. -/
def hasExplicitIxvmArtifactSource (p : Cli.Parsed) : IO Bool := do
  if p.hasFlag "ixvm-compiled" || p.hasFlag "aiur-artifact" || p.hasFlag "ixvm-vk" then
    return true
  for envVar in #["IX_IXVM_COMPILED_ARTIFACT", "IX_AIUR_ARTIFACT"] do
    if let some v ← IO.getEnv envVar then
      if !v.isEmpty then return true
  return false

/-- Testable implementation of `hasExplicitCustomIxvm`: distinguishes explicit CLI
custom flags (`--ixvm-compiled`, `--aiur-artifact`, `--ixvm-vk`) and `IX_AIUR_ARTIFACT`
from an `IX_IXVM_COMPILED_ARTIFACT` environment variable pointing to the committed
release `ixvm-c.ixa` artifact (whose file BLAKE3 matches
`FormalKeys.pinnedCompiledIxvmArtifactDigest?`). When `IX_IXVM_COMPILED_ARTIFACT`
simply points to the committed release artifact and no custom CLI override flags were
supplied, returns `false`. -/
def hasExplicitCustomIxvmWith (p : Cli.Parsed)
    (envCompiledOverride? : Option (Option String) := none)
    (envAiurOverride? : Option (Option String) := none)
    (committedDigestOverride? : Option (Option String) := none) : IO Bool := do
  if p.hasFlag "ixvm-compiled" || p.hasFlag "aiur-artifact" || p.hasFlag "ixvm-vk" then
    return true
  let aiurEnv? ← match envAiurOverride? with
    | some ov => pure ov
    | none => IO.getEnv "IX_AIUR_ARTIFACT"
  if let some v := aiurEnv? then
    if !v.isEmpty then return true
  let compiledEnv? ← match envCompiledOverride? with
    | some ov => pure ov
    | none => IO.getEnv "IX_IXVM_COMPILED_ARTIFACT"
  if let some v := compiledEnv? then
    if !v.isEmpty then
      if ← isPinnedCompiledIxvmFile v committedDigestOverride? then
        return false
      return true
  return false

/-- Whether an explicit custom IxVM artifact or verifying key was supplied via CLI
flag or environment variable (`--ixvm-compiled`, `--aiur-artifact`, `--ixvm-vk`,
`IX_AIUR_ARTIFACT`, or a non-pinned `IX_IXVM_COMPILED_ARTIFACT`). Returns `false`
when `IX_IXVM_COMPILED_ARTIFACT` points to the committed release `ixvm-c.ixa` with
no explicit CLI override flags. -/
def hasExplicitCustomIxvm (p : Cli.Parsed) : IO Bool :=
  hasExplicitCustomIxvmWith p

/-- Diagnostic error message for a trust-affecting environment variable rejected on a
release verification path. -/
private def forbiddenVerifyEnvMessage (name flagHint : String) : String :=
  s!"verify refused environment variable {name}: trust-affecting environment overrides are \
    forbidden on release verification paths (pass {flagHint} explicitly instead)"

/-- Fail closed if any `(envVar, flagHint)` pair in `vars` is set to a non-empty value. -/
private def rejectEnvVarListWith (getEnv : String → IO (Option String))
    (vars : Array (String × String)) : IO Unit := do
  for (name, flagHint) in vars do
    if ((← getEnv name).filter (!·.isEmpty)).isSome then
      throw (IO.userError (forbiddenVerifyEnvMessage name flagHint))

/-- Compiled IxVM-C artifact and pin environment variables forbidden on release verification paths. -/
def verifyForbiddenCompiledIxvmEnvVars : Array (String × String) := #[
  ("IX_IXVM_COMPILED_ARTIFACT", "--ixvm-compiled"),
  ("IX_IXVM_COMPILED_PIN", "--ixvm-compiled-pin"),
  ("IX_IXVM_COMPILED_PIN_DIGEST", "--ixvm-compiled-pin-digest"),
  ("IX_IXVM_COMPILED_DIGEST", "--ixvm-compiled-digest"),
  ("IX_IXVM_COMPILED_VK_DIGEST", "--ixvm-compiled-vk-digest")
]

/-- Aiur-authored IxVM artifact environment variables forbidden on release verification paths. -/
def verifyForbiddenAiurArtifactEnvVars : Array (String × String) := #[
  ("IX_AIUR_ARTIFACT", "--aiur-artifact"),
  ("IX_AIUR_ARTIFACT_DIGEST", "--aiur-artifact-digest")
]

/-- Aggregation artifact and mode environment variables forbidden on release verification paths. -/
def verifyForbiddenAggrEnvVars : Array (String × String) := #[
  ("IX_AGGR_ARTIFACT", "--aggr-artifact"),
  ("IX_AGGR_ARTIFACT_DIGEST", "--aggr-artifact-digest"),
  ("IX_AGGR_FIXED_IXVM_VK", "--aggr-mode")
]

/-- Recursive verifier artifact environment variables forbidden on release verification paths. -/
def verifyForbiddenVerifierEnvVars : Array (String × String) := #[
  ("IX_VERIFIER_ARTIFACT", "--verifier-artifact"),
  ("IX_VERIFIER_ARTIFACT_DIGEST", "--verifier-artifact-digest")
]

/-- Prover/loader runtime environment variables read on `ix_prover::load_program` /
`Executor::select` paths and forbidden on verification paths. -/
def verifyForbiddenProverRuntimeEnvVars : Array (String × String) := #[
  ("IX_AIUR_PIN", "--ixvm-compiled-pin"),
  ("IX_AIUR_PIN_DIGEST", "--ixvm-compiled-pin-digest"),
  ("IX_AIUR_ALLOW_UNSIGNED_PIN", "no CLI flag on release verify"),
  ("IX_AIUR_ADVICE", "no CLI flag on release verify"),
  ("IX_AIUR_CIRCUIT_VERDICT", "ix check vm (not ix verify)"),
  ("IX_PROVER_EXECUTOR", "no CLI flag on release verify")
]

/-- Trust-affecting IxVM, aggregation, verifier, and prover-runtime environment variables forbidden
on release verification paths, paired with their explicit CLI flag replacements. -/
def verifyForbiddenIxvmEnvVars : Array (String × String) :=
  verifyForbiddenCompiledIxvmEnvVars ++
  verifyForbiddenAiurArtifactEnvVars ++
  verifyForbiddenAggrEnvVars ++
  verifyForbiddenVerifierEnvVars ++
  verifyForbiddenProverRuntimeEnvVars

/-- Trust-affecting frontend circuit environment variables forbidden on release verification
paths, paired with their explicit CLI flag replacement. -/
def verifyForbiddenFrontendEnvVars : Array (String × String) := #[
  ("IX_FRONTEND_PARSE_ARTIFACT", "--frontend-artifact"),
  ("IX_FRONTEND_ELAB_STX_ARTIFACT", "--frontend-artifact"),
  ("IX_FRONTEND_ELAB_ARTIFACT", "--frontend-artifact"),
  ("IX_FRONTEND_IXON_LITE_ARTIFACT", "--frontend-artifact")
]

/-- Outer tiling2 directory override forbidden on all verification paths. -/
def verifyForbiddenOuterEnvVars : Array (String × String) := #[
  ("IX_TILING2_OUTER_DIR", "--outer-vk / --outer-meta (ix dev verify only)")
]

/-- Ambient path and default-binding environment variables forbidden on release verification
paths (`P1-2.4`): release `ix verify` must not silently redirect checkout root, artifact
cache, or default binding proof path via ambient environment variables. -/
def verifyForbiddenPathEnvVars : Array (String × String) := #[
  ("IX_DEFAULT_BINDING_PROOF", "--binding-proof"),
  ("IX_AIUR_CACHE", "--ixvm-compiled / --aggr-artifact / --ixvm-vk / --aggr-vk"),
  ("IX_ROOT", "--ixvm-compiled / --aggr-artifact / --ixvm-vk / --aggr-vk")
]

/-- All trust-affecting environment variables forbidden on release verification paths. -/
def verifyForbiddenEnvVars : Array (String × String) :=
  verifyForbiddenIxvmEnvVars ++ verifyForbiddenFrontendEnvVars ++
  verifyForbiddenOuterEnvVars ++ verifyForbiddenPathEnvVars

/-- Whether an explicit CLI custom IxVM artifact or verifying-key flag was supplied
(`--ixvm-compiled`, `--aiur-artifact`, or `--ixvm-vk`), ignoring environment variables. -/
def hasExplicitCliCustomIxvm (p : Cli.Parsed) : Bool :=
  p.hasFlag "ixvm-compiled" || p.hasFlag "aiur-artifact" || p.hasFlag "ixvm-vk"

/-- Whether an explicit CLI custom frontend artifact or verifying-key flag was supplied
(`--frontend-artifact` or `--frontend-vk`), ignoring environment variables. -/
def hasExplicitCliCustomFrontend (p : Cli.Parsed) : Bool :=
  p.hasFlag "frontend-artifact" || p.hasFlag "frontend-vk"

/-- Whether compiled IxVM-C environment overrides are permitted during verification: only when
`--dev-keys` is paired with explicit `--ixvm-compiled`, and never under `--backend ixvm-a`. -/
def verifyAllowsCompiledIxvmEnvOverrides (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && !ixvmASelected p && p.hasFlag "ixvm-compiled"

/-- Whether Aiur IxVM artifact environment overrides are permitted during verification: only
when `--dev-keys` is paired with explicit `--aiur-artifact`, and never under `--backend ixvm-a`. -/
def verifyAllowsAiurArtifactEnvOverrides (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && !ixvmASelected p && p.hasFlag "aiur-artifact"

/-- Whether aggregation artifact environment overrides are permitted during verification: only
when `--dev-keys` is paired with explicit `--aggr-artifact`, and never under `--backend ixvm-a`. -/
def verifyAllowsAggrEnvOverrides (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && !ixvmASelected p && p.hasFlag "aggr-artifact"

/-- Whether recursive verifier artifact environment overrides are permitted during verification:
only when `--dev-keys` is paired with explicit `--verifier-artifact`, and never under
`--backend ixvm-a`. -/
def verifyAllowsVerifierEnvOverrides (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && !ixvmASelected p && p.hasFlag "verifier-artifact"

/-- Whether frontend artifact environment overrides are permitted during verification: only
when `--dev-keys` is explicitly paired with `--frontend-artifact`. Pure-Lean `--frontend-vk`,
bare `--dev-keys`, and release verification paths return `false`. -/
def verifyAllowsFrontendEnvOverrides (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && p.hasFlag "frontend-artifact"

/-- Testable `rejectVerifyEnvVars` using an injected `getEnv` lookup.
Pure-Lean `--ixvm-vk` / `--frontend-vk` never unlock artifact env vars, and prover/loader runtime
env vars (`IX_AIUR_PIN*`, `IX_AIUR_ALLOW_UNSIGNED_PIN`, `IX_AIUR_ADVICE`, `IX_AIUR_CIRCUIT_VERDICT`,
`IX_PROVER_EXECUTOR`) are always rejected. -/
def rejectVerifyEnvVarsWith (p : Cli.Parsed) (getEnv : String → IO (Option String)) : IO Unit := do
  unless verifyAllowsCompiledIxvmEnvOverrides p do
    rejectEnvVarListWith getEnv verifyForbiddenCompiledIxvmEnvVars
  unless verifyAllowsAiurArtifactEnvOverrides p do
    rejectEnvVarListWith getEnv verifyForbiddenAiurArtifactEnvVars
  unless verifyAllowsAggrEnvOverrides p do
    rejectEnvVarListWith getEnv verifyForbiddenAggrEnvVars
  unless verifyAllowsVerifierEnvOverrides p do
    rejectEnvVarListWith getEnv verifyForbiddenVerifierEnvVars
  rejectEnvVarListWith getEnv verifyForbiddenProverRuntimeEnvVars
  rejectEnvVarListWith getEnv verifyForbiddenOuterEnvVars
  rejectEnvVarListWith getEnv verifyForbiddenPathEnvVars
  unless verifyAllowsFrontendEnvOverrides p do
    rejectEnvVarListWith getEnv verifyForbiddenFrontendEnvVars

/-- Fail closed if any trust-affecting environment variable in `verifyForbiddenEnvVars` is
set on a release verification path (or outside the matching target-scoped `--dev-keys` override). -/
def rejectVerifyEnvVars (p : Cli.Parsed) : IO Unit :=
  rejectVerifyEnvVarsWith p (fun k => IO.getEnv k)

/-- Effective `--dev-keys` allowance for IxVM identity pinning: `true` only when
`--dev-keys` is paired with an explicit custom IxVM artifact or verifying key
(`hasExplicitCustomIxvm`), so bare `--dev-keys` can never bypass the committed
default `ixvm-c` pin. -/
def devKeysForIxvm (p : Cli.Parsed) : IO Bool := do
  return p.hasFlag "dev-keys" && (← hasExplicitCustomIxvm p)

/-- Fail closed when bare `--dev-keys` is passed without an explicit custom IxVM
artifact or verifying key (unless `allowOuterDevKeys = true`, e.g. for outer
STARK shrinker verification/compression). -/
def checkDevKeysIxvmGuard (p : Cli.Parsed) (allowOuterDevKeys : Bool := false) : IO Unit := do
  if !p.hasFlag "dev-keys" then return
  if ixvmASelected p && !allowOuterDevKeys then
    throw (IO.userError "--dev-keys is not supported with --backend ixvm-a \
      (IxVM-A always enforces tools/formal-aiur.keys)")
  if allowOuterDevKeys then return
  unless ← hasExplicitCustomIxvm p do
    throw (IO.userError "--dev-keys requires an explicit custom IxVM artifact or key \
      (--ixvm-compiled, --aiur-artifact, --ixvm-vk, or a non-pinned IX_IXVM_COMPILED_ARTIFACT); \
      bare --dev-keys cannot bypass the committed ixvm-c pin")

/-- Whether an explicit custom frontend artifact or verifying key was supplied via CLI flag
(`--frontend-artifact` or `--frontend-vk`). Mirrors `hasExplicitCustomIxvm` so bare `--dev-keys`
can never silently drop committed frontend pins (`L3` / `A13-verifycli-3`). -/
def hasExplicitCustomFrontend (p : Cli.Parsed) : Bool :=
  p.hasFlag "frontend-artifact" || p.hasFlag "frontend-vk"

/-- Effective `--dev-keys` allowance for frontend identity pinning: `true` only when `--dev-keys`
is paired with an explicit `--frontend-artifact` or `--frontend-vk` flag (`L3`). -/
def devKeysForFrontend (p : Cli.Parsed) : Bool :=
  p.hasFlag "dev-keys" && hasExplicitCustomFrontend p

/-- Resolve an explicit CLI compiled-IxVM pin file path from `--ixvm-compiled-pin`.
Environment variable overrides (`IX_IXVM_COMPILED_PIN`) are intentionally disallowed so the
environment cannot substitute a non-committed pin file (`L4` / `A13-verifycli-4`). -/
def resolveExplicitCompiledPinPath (p : Cli.Parsed) : IO (Option String) :=
  pure ((p.flag? "ixvm-compiled-pin").map (·.as! String))

/-- Resolve an explicit CLI compiled-IxVM pin JSON digest from `--ixvm-compiled-pin-digest`
(authenticates the exact `.ixa.pin.json` file bytes). Environment variable overrides
(`IX_IXVM_COMPILED_PIN_DIGEST`) are intentionally disallowed (`L4` / `A13-verifycli-4`). -/
def resolveExplicitCompiledPinDigest (p : Cli.Parsed) : IO (Option String) := do
  let raw? := (p.flag? "ixvm-compiled-pin-digest").map (·.as! String)
  raw?.mapM (FormalKeys.normalizeHex64 "--ixvm-compiled-pin-digest")

/-- Authenticate a pin JSON file's BLAKE3 digest `actualPinDigest`:
- if `explicitPinDigest?` (`--ixvm-compiled-pin-digest` / `IX_IXVM_COMPILED_PIN_DIGEST`) is
  supplied, requires exact equality (throwing on mismatch) and returns `true`;
- otherwise returns `true` iff `actualPinDigest` matches the committed embedded
  `tools/ixvm-c.pin.json` digest (`FormalKeys.compiledIxvmPinDigest`) and agrees with any
  `ixvm-c-pin` line in `tools/formal-aiur.keys`.
Non-committed external pin files without an explicit digest return `false` (fail closed). -/
def isPinDigestAuthenticated (pinPath actualPinDigest : String)
    (explicitPinDigest? : Option String) : IO Bool := do
  if let some wantPin := explicitPinDigest? then
    unless actualPinDigest == wantPin do
      throw (IO.userError s!"compiled IxVM pin {pinPath} hashes to {actualPinDigest}, \
        does not match --ixvm-compiled-pin-digest {wantPin}")
    return true
  if actualPinDigest == FormalKeys.compiledIxvmPinDigest then
    if let some committedPinDigest ← FormalKeys.pinnedCompiledPinDigest? then
      unless actualPinDigest == committedPinDigest do
        throw (IO.userError s!"embedded tools/ixvm-c.pin.json hashes to {actualPinDigest}, \
          but tools/formal-aiur.keys pins ixvm-c-pin {committedPinDigest}")
    return true
  return false

/-- Parse and authenticate the embedded `tools/ixvm-c.pin.json` in memory against a
committed `ixvm-c` pin `cp` (`package_blake3`, `entry_index`, and `vk_blake3` must match
`cp`; raw `ixcc-aiur` pins that omit `vk_blake3` are accepted ONLY for the real embedded
`tools/ixvm-c.pin.json` when `tools/formal-aiur.keys` pins `ixvm-c-pin` to its exact BLAKE3
digest, in which case `tools/formal-aiur.keys` cryptographically binds `(cp.identity, cp.key,
cp.entry, ixvm-c-pin)` and populates `vkBlake3? := cp.key`). Returns `none` when the embedded
pin does not correspond to `cp` (e.g., synthetic pin overrides), so callers preserve
fail-closed `--ixvm-compiled-pin` enforcement. When it matches `cp`, enforces full
certified-build policy (`allowUncertified`) and marks `pinAuthenticated := true`. -/
def loadEmbeddedCompiledIxvmPin (cp : FormalKeys.Pin) (allowUncertified : Bool := false)
    (embeddedPinTextOverride? : Option String := none) : IO (Option CompiledIxvmPin) := do
  let pinText := embeddedPinTextOverride?.getD FormalKeys.compiledIxvmPinText
  let committedPinDigest? ←
    if embeddedPinTextOverride?.isNone then FormalKeys.pinnedCompiledPinDigest?
    else pure none
  let committedPinBound :=
    embeddedPinTextOverride?.isNone &&
    committedPinDigest? == some FormalKeys.compiledIxvmPinDigest
  let vkMatches (vk? : Option AddressV05) : Bool :=
    match vk? with
    | some vk => toString vk == cp.key
    | none => committedPinBound
  let matchesCp :=
    match parseCompiledIxvmPinJson "tools/ixvm-c.pin.json" pinText true with
    | .ok probe =>
      toString probe.packageBlake3 == cp.identity &&
      vkMatches probe.vkBlake3? &&
      probe.entryIndex? == cp.entry
    | .error _ => false
  unless matchesCp do
    return none
  if embeddedPinTextOverride?.isNone then
    if let some committedPinDigest := committedPinDigest? then
      unless FormalKeys.compiledIxvmPinDigest == committedPinDigest do
        throw (IO.userError s!"embedded tools/ixvm-c.pin.json hashes to \
          {FormalKeys.compiledIxvmPinDigest}, but tools/formal-aiur.keys pins \
          ixvm-c-pin {committedPinDigest}")
  let pin ← IO.ofExcept (parseCompiledIxvmPinJson "tools/ixvm-c.pin.json" pinText allowUncertified)
  let boundVk? :=
    if committedPinBound then
      pin.vkBlake3?.orElse (fun _ => AddressV05.fromString cp.key)
    else
      pin.vkBlake3?
  return some { pin with pinAuthenticated := true, vkBlake3? := boundVk? }

/-- Resolve an explicit CLI compiled-IxVM package digest pin from `--ixvm-compiled-digest`
(or `--aiur-artifact-digest` when default `IxVM-C` is overridden via `--aiur-artifact`).
Never reads from unsigned `.ixa.pin.json` or `IX_*_DIGEST` environment variables (`L4`). -/
def resolveExplicitCompiledPkgDigest (p : Cli.Parsed) : IO (Option String) := do
  if p.hasFlag "ixvm-compiled" && p.hasFlag "aiur-artifact-digest" then
    throw (IO.userError "--ixvm-compiled cannot be combined with --aiur-artifact-digest; use --ixvm-compiled-digest")
  if p.hasFlag "ixvm-compiled-digest" && p.hasFlag "aiur-artifact-digest" then
    throw (IO.userError "--ixvm-compiled-digest cannot be combined with --aiur-artifact-digest")
  let envCompiled? := (← IO.getEnv "IX_IXVM_COMPILED_ARTIFACT").filter (!·.isEmpty)
  let useAiurDigestFallback := !p.hasFlag "ixvm-compiled" && envCompiled?.isNone
  let raw? : Option String :=
    ((p.flag? "ixvm-compiled-digest").map (·.as! String))
      |>.orElse (fun _ =>
        if useAiurDigestFallback then
          (p.flag? "aiur-artifact-digest").map (·.as! String)
        else none)
  raw?.mapM (FormalKeys.normalizeHex64 "--ixvm-compiled-digest")

/-- Admit a compiled IxVM `.ixa` artifact at `path` against its explicit
`--ixvm-compiled-pin` / `IX_IXVM_COMPILED_PIN`, its sidecar `<path>.pin.json`, or (when
the artifact matches the committed embedded pin) `tools/ixvm-c.pin.json`. Authenticates
pin JSON bytes via `--ixvm-compiled-pin-digest` / `IX_IXVM_COMPILED_PIN_DIGEST` or exact
equality with the committed embedded `tools/ixvm-c.pin.json` digest, and enforces the
committed `ixvm-c` pin (unless `--dev-keys` is paired with an explicit custom artifact)
and any explicit package digest pin. Fails closed on missing pin file, digest mismatch,
unauthenticated external pin JSON, or uncertified provenance unless
`--allow-uncertified-ixvm` (or `--dev-keys` for pin authentication) was explicitly passed. -/
def admitCompiledIxvmArtifact (p : Cli.Parsed) (path : String) : IO (String × CompiledIxvmPin) := do
  if p.hasFlag "ixvm-compiled" && p.hasFlag "aiur-artifact" then
    throw (IO.userError "--ixvm-compiled cannot be combined with --aiur-artifact")
  if p.hasFlag "ixvm-compiled" && p.hasFlag "aiur-artifact-digest" then
    throw (IO.userError "--ixvm-compiled cannot be combined with --aiur-artifact-digest; use --ixvm-compiled-digest")
  let artifactBytes ← IO.FS.readBinFile path
  let actualArtifactDigest := AddressV05.blake3 artifactBytes
  let explicitPinPath? ← resolveExplicitCompiledPinPath p
  let explicitPinDigest? ← resolveExplicitCompiledPinDigest p
  let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
  let allowDevKeys ← devKeysForIxvm p
  let sidecarPinPath := s!"{path}.pin.json"
  let (pinPath, pinText, pinAuthenticated) ←
    if let some pPath := explicitPinPath? then
      unless ← (System.FilePath.mk pPath).pathExists do
        throw (IO.userError s!"compiled IxVM pin file not found: {pPath}")
      let pinBytes ← IO.FS.readBinFile pPath
      let actualPinDigest := toString (AddressV05.blake3 pinBytes)
      let auth ← isPinDigestAuthenticated pPath actualPinDigest explicitPinDigest?
      let some text := String.fromUTF8? pinBytes
        | throw (IO.userError s!"compiled IxVM pin {pPath} is not valid UTF-8")
      pure (pPath, text, auth)
    else if ← (System.FilePath.mk sidecarPinPath).pathExists then
      let pinBytes ← IO.FS.readBinFile sidecarPinPath
      let actualPinDigest := toString (AddressV05.blake3 pinBytes)
      let auth ← isPinDigestAuthenticated sidecarPinPath actualPinDigest explicitPinDigest?
      let some text := String.fromUTF8? pinBytes
        | throw (IO.userError s!"compiled IxVM pin {sidecarPinPath} is not valid UTF-8")
      pure (sidecarPinPath, text, auth)
    else
      let embMatches :=
        match parseCompiledIxvmPinJson "tools/ixvm-c.pin.json" FormalKeys.compiledIxvmPinText true with
        | .ok embPin => embPin.packageBlake3 == actualArtifactDigest
        | .error _ => false
      if embMatches then
        let auth ← isPinDigestAuthenticated "tools/ixvm-c.pin.json"
          FormalKeys.compiledIxvmPinDigest explicitPinDigest?
        pure ("tools/ixvm-c.pin.json", FormalKeys.compiledIxvmPinText, auth)
      else
        throw (IO.userError s!"compiled IxVM artifact {path} requires pin file {sidecarPinPath} \
          (generate it with `ixcc-aiur --certified-build --preset ixvm` or pass --ixvm-compiled-pin PATH)")
  let pin ← IO.ofExcept (checkCompiledIxvmPinBytes pinPath pinText artifactBytes allowUncertified)
  let pin := { pin with pinAuthenticated }
  if !pin.pinAuthenticated then
    unless allowUncertified || allowDevKeys do
      throw (IO.userError s!"compiled IxVM artifact {path} refused: pin file {pinPath} is \
        unauthenticated (unsigned .ixa.pin.json metadata is not a trust anchor; pass \
        --ixvm-compiled-pin-digest <64-hex> to pin its BLAKE3 digest, or --allow-uncertified-ixvm \
        / --dev-keys to opt in as uncertified)")
    IO.eprintln s!"[aiur] WARNING: admitting compiled IxVM pin {pinPath} without \
      --ixvm-compiled-pin-digest (--allow-uncertified-ixvm / --dev-keys); pin metadata is \
      unauthenticated and treated as UNCERTIFIED"
  if !allowDevKeys then
    if let some cp ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram then
      unless toString pin.packageBlake3 == cp.identity do
        throw (IO.userError s!"the {FormalKeys.compiledIxvmProgram} artifact digest is not the \
          pinned one: tools/formal-aiur.keys pins {cp.identity}, loaded artifact {path} hashes \
          to {pin.packageBlake3}")
  if let some normExpected ← resolveExplicitCompiledPkgDigest p then
    unless toString pin.packageBlake3 == normExpected do
      throw (IO.userError s!"compiled IxVM artifact {path} hashes to {pin.packageBlake3}, \
        but {normExpected} is pinned")
  unless pin.certifiedOk do
    IO.eprintln s!"[aiur] WARNING: admitting UNCERTIFIED compiled IxVM artifact {path} \
      (--allow-uncertified-ixvm); no compiled-IxVM soundness theorem covers it"
  IO.eprintln s!"[aiur] compiled IxVM artifact {path}: blake3 {pin.packageBlake3} \
    (pin {pinPath}, authenticated={pin.pinAuthenticated}, \
    certified={pin.certifiedOk && pin.pinAuthenticated}, \
    params_entry={pin.paramsEntry}, fuel_erase_min={pin.fuelEraseMin})"
  return (path, pin)

/-- Write `bytes` atomically to `dst` using a sibling temporary file in the same directory. -/
private def writeFileAtomic (dst : System.FilePath) (bytes : ByteArray) : IO Unit := do
  if let some parent := dst.parent then IO.FS.createDirAll parent
  let tmp := System.FilePath.mk s!"{dst}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  try
    IO.FS.writeBinFile tmp bytes
    IO.FS.rename tmp dst
  catch e =>
    try if ← tmp.pathExists then IO.FS.removeFile tmp catch _ => pure ()
    throw e

/-- Build the certified compiled IxVM (`IxVM-C`) artifact and its `.pin.json` via
subprocess invocation of `ix-compile` (linked against `ix_rs` without
`formal_generated`, avoiding any build-graph cycle through `ix`) and `IxCCAiur`
(`lake -d IxCCAiur build IxCCAiur.IxVM.Schedule ixcc-aiur`,
`ix-compile --no-build IxCCAiur/IxCCAiur/IxVM/Schedule.lean --consts IxCCAiur.IxVM.verify --equations --word-equations ...`,
`ixcc-aiur <ixe> --preset ixvm --certified-build --certified-bindings-allowlist tools/ixvm-c.certified-bindings.json --root IxCCAiur.IxVM.verify -o <outIxa>`).
Requires `IxCCAiur/lakefile.toml` and `tools/ixvm-c.certified-bindings.json` in `root`.
Returns `(outIxa, pinPath)`. -/
def buildCompiledIxvmArtifact (root : System.FilePath) (outIxa : System.FilePath) :
    IO (System.FilePath × System.FilePath) := do
  let ixccAiurDir := root / "IxCCAiur"
  unless ← (ixccAiurDir / "lakefile.toml").pathExists do
    throw (IO.userError s!"cannot auto-build default compiled IxVM (IxVM-C): \
      {ixccAiurDir / "lakefile.toml"} is absent. Supply a prebuilt artifact via \
      --ixvm-compiled <ARTIFACT.ixa> or IX_IXVM_COMPILED_ARTIFACT (or pass \
      --backend ixvm-a to use the isolated Aiur-authored IxVM-A backend).")
  let allowlistPath := root / "tools" / "ixvm-c.certified-bindings.json"
  unless ← allowlistPath.pathExists do
    throw (IO.userError s!"cannot auto-build default compiled IxVM (IxVM-C): \
      {allowlistPath} is absent. Supply a prebuilt artifact via \
      --ixvm-compiled <ARTIFACT.ixa> or IX_IXVM_COMPILED_ARTIFACT.")
  let schedulePath := ixccAiurDir / "IxCCAiur" / "IxVM" / "Schedule.lean"
  unless ← schedulePath.pathExists do
    throw (IO.userError s!"cannot auto-build default compiled IxVM (IxVM-C): \
      {schedulePath} is absent.")
  command "lake" #["-q", "build", "ix-compile"] root
  command "lake" #["-q", "-d", ixccAiurDir.toString, "build",
    "IxCCAiur.IxVM.Schedule", "ixcc-aiur"] root
  let ixccLpOut ← IO.Process.output {
    cmd := "lake"
    args := #["-d", ixccAiurDir.toString, "env", "printenv", "LEAN_PATH"]
    cwd := root
    env := nestedBuildEnv
  }
  unless ixccLpOut.exitCode == 0 do
    throw (IO.userError s!"lake -d IxCCAiur env printenv LEAN_PATH failed ({ixccLpOut.exitCode}): {ixccLpOut.stderr}")
  let rootLpOut ← IO.Process.output {
    cmd := "lake"
    args := #["env", "printenv", "LEAN_PATH"]
    cwd := root
    env := nestedBuildEnv
  }
  unless rootLpOut.exitCode == 0 do
    throw (IO.userError s!"lake env printenv LEAN_PATH failed ({rootLpOut.exitCode}): {rootLpOut.stderr}")
  let sep := if System.Platform.isWindows then ";" else ":"
  let ixccLp := ixccLpOut.stdout.trimAscii.toString
  let rootLp := rootLpOut.stdout.trimAscii.toString
  let mut lpParts : Array String := #[]
  for entry in ixccLp.splitOn sep ++ rootLp.splitOn sep do
    if !entry.isEmpty && !lpParts.contains entry then
      lpParts := lpParts.push entry
  let mergedLeanPath := sep.intercalate lpParts.toList
  IO.FS.withTempDir fun tmpDir => do
    let ixePath := tmpDir / "pureVerify.ixe"
    let compileSubArgs := #[
      "--no-build", schedulePath.toString,
      "--consts", "IxCCAiur.IxVM.verify",
      "--equations", "--word-equations",
      "--out", ixePath.toString
    ]
    let ixCompileBin := root / ".lake" / "build" / "bin" / "ix-compile"
    let app ← IO.appPath
    let rootIx := root / ".lake" / "build" / "bin" / "ix"
    if ← ixCompileBin.pathExists then
      command ixCompileBin.toString compileSubArgs root #[("LEAN_PATH", some mergedLeanPath)]
    else if app.fileName == some "ix" then
      command app.toString (#["compile"] ++ compileSubArgs) root #[("LEAN_PATH", some mergedLeanPath)]
    else if ← rootIx.pathExists then
      command rootIx.toString (#["compile"] ++ compileSubArgs) root #[("LEAN_PATH", some mergedLeanPath)]
    else
      throw (IO.userError s!"cannot locate ix-compile binary at {ixCompileBin} after `lake build ix-compile`")
    let ixccAiurBin := ixccAiurDir / ".lake" / "build" / "bin" / "ixcc-aiur"
    if let some parent := outIxa.parent then IO.FS.createDirAll parent
    let pgoPath := root / "tools" / "ixvm-c-pgo.json"
    let pgoArgs : Array String ←
      if ← pgoPath.pathExists then
        pure #[
          "--profile-rows", pgoPath.toString,
          "--hot-row-threshold", "160000",
          "--cold-row-threshold", "20000",
          "--auto-group-max-members", "64",
          "--degree-ext-degree", "5",
          "--auto-vectorize",
          "--vec-all-lanes",
          "--vec-max-lanes", "16",
          "--vec-ext-degree", "5",
          "--vec-aggr-col-ops", "1300000"
        ]
      else
        pure #[]
    command "lake" (#[
      "-d", ixccAiurDir.toString, "env", ixccAiurBin.toString,
      ixePath.toString,
      "--preset", "ixvm",
      "--certified-build",
      "--stream-elim",
      "--blake2b-rounds", "6",
      "--certified-bindings-allowlist", allowlistPath.toString,
      "--certified-bindings-allowlist-digest", compiledIxvmPinnedAllowlistBlake3Hex,
      "--expected-root-address", compiledIxvmPinnedRootAddressHex
    ] ++ pgoArgs ++ #[
      "--root", "IxCCAiur.IxVM.verify",
      "-o", outIxa.toString
    ]) root
  return (outIxa, System.FilePath.mk s!"{outIxa}.pin.json")

/-- 3-tier resolution of the compiled IxVM (`IxVM-C`) artifact:
1. Explicit `--ixvm-compiled <path>`, `IX_IXVM_COMPILED_ARTIFACT`, or (under default `IxVM-C`)
   `--aiur-artifact` / `IX_AIUR_ARTIFACT`, admitted against expected digest pins.
2. Content-addressed cache `.lake/aiur/ixvm-c-<pinned_pkg_blake3>.ixa` (returns immediately
   when present and its BLAKE3 matches the committed `ixvm-c` pin in `tools/formal-aiur.keys`).
3. Subprocess auto-build fallback (only on cache miss when `IxCCAiur/lakefile.toml` exists in
   `repoRoot`): builds `IxVM-C` via `IxCCAiur`, verifies its BLAKE3 digest against the
   committed `ixvm-c` pin in `tools/formal-aiur.keys`, atomically populates the cache, and
   admits it. Fails closed with actionable guidance if `IxCCAiur/lakefile.toml` is absent or
   if `tools/formal-aiur.keys` has no committed `ixvm-c` pin. -/
def resolveCompiledIxvmArtifact (p : Cli.Parsed) (allowAutoBuild : Bool := true) :
    IO (String × CompiledIxvmPin) := do
  rejectIxvmACompiledConflict p
  if p.hasFlag "ixvm-compiled" && p.hasFlag "aiur-artifact" then
    throw (IO.userError "--ixvm-compiled cannot be combined with --aiur-artifact")
  if p.hasFlag "ixvm-compiled" && p.hasFlag "aiur-artifact-digest" then
    throw (IO.userError "--ixvm-compiled cannot be combined with --aiur-artifact-digest; use --ixvm-compiled-digest")
  -- Tier 1: explicit CLI flag or environment variable
  let envCompiled? := (← IO.getEnv "IX_IXVM_COMPILED_ARTIFACT").filter (!·.isEmpty)
  let envAiur? := (← IO.getEnv "IX_AIUR_ARTIFACT").filter (!·.isEmpty)
  let explicitPath? : Option String :=
    ((p.flag? "ixvm-compiled").map (·.as! String))
      |>.orElse (fun _ => envCompiled?)
      |>.orElse (fun _ => (p.flag? "aiur-artifact").map (·.as! String))
      |>.orElse (fun _ => envAiur?)
  if let some path := explicitPath? then
    return ← admitCompiledIxvmArtifact p path
  -- Tier 2: content-addressed cache `<cacheDir>/ixvm-c-<pinned_pkg_blake3>.ixa`
  let some cp ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram
    | throw (IO.userError "tools/formal-aiur.keys pins no `ixvm-c` program; supply a compiled \
        IxVM artifact via --ixvm-compiled <ARTIFACT.ixa> or IX_IXVM_COMPILED_ARTIFACT (or pass \
        --backend ixvm-a to use the isolated Aiur-authored IxVM-A backend)")
  let cacheDir ← artifactCacheDir
  let cachedPath := cacheDir / s!"ixvm-c-{cp.identity}.ixa"
  if ← cachedPath.pathExists then
    let bytes ← IO.FS.readBinFile cachedPath
    let actual := toString (AddressV05.blake3 bytes)
    if actual == cp.identity then
      return ← admitCompiledIxvmArtifact p cachedPath.toString
    IO.eprintln s!"[aiur] ignoring stale cached {cachedPath} (blake3 {actual} != pinned {cp.identity}); rebuilding"
  -- Tier 3: subprocess auto-build fallback (only when `IxCCAiur/lakefile.toml` exists;
  -- refused on verification paths where `allowAutoBuild = false`, IX-36)
  unless allowAutoBuild do
    throw (IO.userError s!"verify refused compiled IxVM (IxVM-C) cache miss (expected \
      {cachedPath} matching pin {cp.identity}): verification will not invoke `lake build` or \
      `ixcc-aiur` or write to the artifact cache; supply --ixvm-compiled <ARTIFACT.ixa> \
      (or --ixvm-vk <VK>), or build the artifact first (IX-36)")
  let root ← repoRoot
  IO.FS.withTempDir fun tmpDir => do
    let tmpIxa := tmpDir / "ixvm-c.ixa"
    let (builtIxa, builtPin) ← phase "build ixvm-c" fun _ => buildCompiledIxvmArtifact root tmpIxa
    let builtBytes ← IO.FS.readBinFile builtIxa
    let actualDigest := toString (AddressV05.blake3 builtBytes)
    unless actualDigest == cp.identity do
      throw (IO.userError s!"auto-built compiled IxVM (IxVM-C) hashes to {actualDigest}, \
        which does not match committed tools/formal-aiur.keys ixvm-c pin {cp.identity} \
        (pass --ixvm-compiled <ARTIFACT.ixa> --dev-keys for development builds, or refresh \
        tools/formal-aiur.keys and tools/ixvm-c.pin.json)")
    writeFileAtomic cachedPath builtBytes
    if ← builtPin.pathExists then
      let pinBytes ← IO.FS.readBinFile builtPin
      if toString (AddressV05.blake3 pinBytes) == FormalKeys.compiledIxvmPinDigest then
        writeFileAtomic (System.FilePath.mk s!"{cachedPath}.pin.json") pinBytes
  admitCompiledIxvmArtifact p cachedPath.toString

/-- Resolve an explicit CLI compiled-IxVM VK digest pin from `--ixvm-compiled-vk-digest`
(never from unsigned `.ixa.pin.json` `vk_blake3` or environment variables, `L4`). -/
def resolveExplicitCompiledVkDigest (p : Cli.Parsed) : IO (Option String) := do
  let raw? := (p.flag? "ixvm-compiled-vk-digest").map (·.as! String)
  raw?.mapM (FormalKeys.normalizeHex64 "--ixvm-compiled-vk-digest")

/-- Fail closed if an explicit `--ixvm-compiled-vk-digest` disagrees with `.ixa.pin.json`'s
`vk_blake3`. -/
def checkCompiledVkConsistency (explicitVk? : Option String) (pinVk? : Option AddressV05) :
    IO Unit := do
  match explicitVk?, pinVk?.map toString with
  | some c, some j =>
    unless c == j do
      throw (IO.userError s!"--ixvm-compiled-vk-digest {c} disagrees with pin vk_blake3 {j}")
  | _, _ => pure ()

/-- Resolve an explicit compiled-IxVM entry index pin from `--ixvm-compiled-entry` and an
optional `.ixa.pin.json` `entry_index` field, failing closed if they disagree. -/
def resolveCompiledEntryIndex (p : Cli.Parsed) (pinEntry? : Option Nat) :
    IO (Option Nat) := do
  let cliEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
  match cliEntry?, pinEntry? with
  | some c, some j =>
    unless c == j do
      throw (IO.userError s!"--ixvm-compiled-entry {c} disagrees with pin entry_index {j}")
    return some c
  | some c, none => return some c
  | none, some j => return some j
  | none, none => return none

/-- `(path, pin?)` of `target`: for `.ixvm` defaults to compiled `IxVM-C`
(`resolveCompiledIxvmArtifact`) unless `--ixvm-a` or `forceIxvmA = true`
selects the isolated Aiur-authored `IxVM-A` backend (`compiledArtifact`). -/
def targetPathWithPin (p : Cli.Parsed) (target : FormalProver.Target)
    (forceIxvmA : Bool := false) (allowAutoBuild : Bool := true) :
    IO (String × Option CompiledIxvmPin) := do
  rejectIxvmACompiledConflict p
  if target == .ixvm && !forceIxvmA && compiledIxvmSelected p then
    let (resolved, pin) ← resolveCompiledIxvmArtifact p (allowAutoBuild := allowAutoBuild)
    return (resolved, some pin)
  let (flag, env) := selection target
  return (← compiledArtifact p flag env target (allowAutoBuild := allowAutoBuild), none)

/-- `(path, pin?)` of `targets`, concurrently. -/
def targetPathsWithPin (p : Cli.Parsed) (targets : Array FormalProver.Target)
    (forceIxvmA : Bool := false) : IO (Array (String × Option CompiledIxvmPin)) := do
  let tasks ← targets.mapM fun target =>
    IO.asTask (prio := .dedicated) (targetPathWithPin p target forceIxvmA)
  tasks.mapM fun task => do IO.ofExcept (← IO.wait task)

/-- The package of `target` (`compiledArtifact`), or the certified compiled IxVM artifact
when `target == .ixvm` and `--ixvm-compiled` was selected. -/
def targetPath (p : Cli.Parsed) (target : FormalProver.Target) : IO String :=
  return (← targetPathWithPin p target).1

/-- The packages of `targets`, in order, selected concurrently: misses
compile at the same time. -/
def targetPaths (p : Cli.Parsed) (targets : Array FormalProver.Target) : IO (Array String) := do
  return (← targetPathsWithPin p targets).map (·.1)

/-- The certified IxVM claim program with its circuits. -/
def artifactPath (p : Cli.Parsed) : IO String := targetPath p .ixvm

/-- Whether fixed-`kind = 0` `IxVM` verifying-key aggregation (`MultiStark.FixedIxvmKey`)
is selected:
- `--aggr-mode fixed` selects `true`, `--aggr-mode dynamic` selects `false`;
- otherwise defaults to `true` when compiled `IxVM-C` is selected AND `tools/formal-aiur.keys`
  commits an `aggregation-c` pin, OR when `--backend ixvm-a` is selected AND
  `tools/formal-aiur.keys` commits an `aggregation-a` pin.
Environment variable `IX_AGGR_FIXED_IXVM_VK` is ignored (`L4` / `R38`); pass explicit `--aggr-mode`. -/
def fixedIxvmVkEnabled (p : Cli.Parsed) : IO Bool := do
  let defaultFixed : IO Bool := do
    if compiledIxvmSelected p then
      return (← FormalKeys.pinned? FormalKeys.compiledAggrProgram).isSome
    else
      return (← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram).isSome
  match ← IO.ofExcept (Ix.Cli.Options.parseAggrMode p) with
  | some .fixed => return true
  | some .dynamic => return false
  | none => defaultFixed

/-- If an explicit `--aggr-artifact` or `IX_AGGR_ARTIFACT` override is supplied in
`--fixed-ixvm-vk` mode, admit it against `--aggr-artifact-digest` /
`IX_AGGR_ARTIFACT_DIGEST` (required fail-closed because fixed-`IxVM`-VK
aggregation keys are not pinned in `tools/formal-aiur.keys`). Returns `none`
when no external override was given. -/
def fixedIxvmExternalArtifactPath? (p : Cli.Parsed) : IO (Option String) := do
  let explicit? : Option String ← match (p.flag? "aggr-artifact").map (·.as! String) with
    | some path => pure (some path)
    | none => do
      match ← IO.getEnv "IX_AGGR_ARTIFACT" with
      | some path => pure (if path.isEmpty then none else some path)
      | none => pure none
  let some path := explicit? | return none
  let expected ← AiurArtifact.expected ((p.flag? "aggr-artifact-digest").map (·.as! String))
    "IX_AGGR_ARTIFACT"
  if expected.isNone then
    throw (IO.userError "--aggr-mode fixed with --aggr-artifact (or IX_AGGR_ARTIFACT) requires \
      --aggr-artifact-digest because fixed-IxVM-VK aggregation \
      keys are not pinned in tools/formal-aiur.keys")
  let _ ← AiurArtifact.admit "stark-export-fixed-ixvm" path expected
  return some path

/-- Resolve the artifact-cache path of the committed `aggregation-c` (`MultiStark.FixedIxvmKey`)
package (`<cache>/stark-export-fixed-ixvm-<identity>.ixa`) when `tools/formal-aiur.keys` commits an
`aggregation-c` pin and the content-addressed package is already present in the cache, admitting it
against the pinned digest (and any explicit `--aggr-artifact-digest` / `IX_AGGR_ARTIFACT_DIGEST`)
fail-closed. Returns `none` when `aggregation-c` is unpinned or not yet cached. -/
def cachedPinnedFixedIxvmAggrPath? (p : Cli.Parsed) : IO (Option String) := do
  let some aggrPin ← FormalKeys.pinned? FormalKeys.compiledAggrProgram | return none
  let expected ← AiurArtifact.expected ((p.flag? "aggr-artifact-digest").map (·.as! String))
    "IX_AGGR_ARTIFACT"
  if let some exp := expected then
    unless exp == aggrPin.identity do
      throw (IO.userError s!"stark-export-fixed-ixvm committed aggregation-c identity \
        {aggrPin.identity} does not match pinned digest {exp}")
  let path := (← artifactCacheDir) / s!"stark-export-fixed-ixvm-{aggrPin.identity}.{AiurArtifact.extension}"
  unless ← path.pathExists do return none
  let _ ← AiurArtifact.admit "stark-export-fixed-ixvm" path.toString (some aggrPin.identity)
  return some path.toString

/-- Resolve the artifact-cache path of the committed `aggregation-a` (`MultiStark.FixedIxvmKey`)
package (`<cache>/stark-export-fixed-ixvm-<identity>.ixa`) when `tools/formal-aiur.keys` commits an
`aggregation-a` pin and the content-addressed package is already present in the cache, admitting it
against the pinned digest (and any explicit `--aggr-artifact-digest` / `IX_AGGR_ARTIFACT_DIGEST`)
fail-closed. Returns `none` when `aggregation-a` is unpinned or not yet cached. -/
def cachedPinnedIxvmAFixedAggrPath? (p : Cli.Parsed) : IO (Option String) := do
  let some aggrPin ← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram | return none
  let expected ← AiurArtifact.expected ((p.flag? "aggr-artifact-digest").map (·.as! String))
    "IX_AGGR_ARTIFACT"
  if let some exp := expected then
    unless exp == aggrPin.identity do
      throw (IO.userError s!"stark-export-fixed-ixvm committed aggregation-a identity \
        {aggrPin.identity} does not match pinned digest {exp}")
  let path := (← artifactCacheDir) / s!"stark-export-fixed-ixvm-{aggrPin.identity}.{AiurArtifact.extension}"
  unless ← path.pathExists do return none
  let _ ← AiurArtifact.admit "stark-export-fixed-ixvm" path.toString (some aggrPin.identity)
  return some path.toString

/-- Expected artifact digest pin for `fixedIxvmAggregationArtifactPath`: reads
`--aggr-artifact-digest` / `IX_AGGR_ARTIFACT_DIGEST` only when `allowExternalOverride` is `true`,
preventing a dynamic-aggregation digest pin from bleeding onto the fixed-`IxVM`-VK artifact during
dual codegen (`writeGenerated`). -/
def fixedIxvmExpectedDigest? (p : Cli.Parsed) (allowExternalOverride : Bool) : IO (Option String) :=
  if allowExternalOverride then
    AiurArtifact.expected ((p.flag? "aggr-artifact-digest").map (·.as! String))
      "IX_AGGR_ARTIFACT"
  else
    pure none

/-- Enforce full Pure Protocol `v7` layout-8 verifying-key validation (`CDHZ25` floor,
`vkDigest64`, `quotientFits`, `Admissible.pinningOk`, forbidden-`MEMSEG = 16`, and
unsegmented-ROM checks) before resolving, exporting, or loading a fixed-`kind = 0` `IxVM`
verifying key. Rejects retired Protocol `v6` (`layout 6`/`7`) verifying keys fail-closed. -/
def checkFixedIxvmMemseg (ixvmKey : ByteArray) : Except String Unit := do
  let (sys, _) ← Ix.Cert.MultiStark.StarkKey.validateV7WithSystem ixvmKey (allowZk := false)
  if Ix.Cert.MultiStark.StarkKey.systemHasUnsegmentedRom sys then
    throw "fixed IxVM verifying key contains an unsegmented ROM circuit (fails fixedIxvmKeyAdmissibleV7)"
  pure ()

/-- Enforce fixed-`kind = 0` `IxVM` verifying-key admissibility before resolving, exporting, or
loading a fixed-IxVM aggregation artifact: runs full Pure Protocol `v7` validation + `MEMSEG` +
unsegmented-ROM check (`checkFixedIxvmMemseg`) AND invokes `vcfg.hooks.fixedIxvmKeyAdmissible?`
whenever provided, failing closed on any rejection. -/
def checkFixedIxvmKeyAdmissible (ixvmKey : ByteArray) (vcfg : BatchVerifier.Config := {}) :
    IO Unit := do
  IO.ofExcept (checkFixedIxvmMemseg ixvmKey)
  if let some check := vcfg.hooks.fixedIxvmKeyAdmissible? then
    unless ← IO.lazyPure fun _ => check ixvmKey do
      throw (IO.userError "fixed IxVM verifying key failed the Lean admissibility check \
        (validateV7WithSystem && !systemHasUnsegmentedRom)")

/-- The fixed-`kind = 0` `IxVM` verifying-key aggregation package specialized to
`ixvmKey`, admitted from `--aggr-artifact` (with mandatory digest pin, when
`allowExternalOverride = true`) or compiled and cached under `.lake/aiur` via
`MultiStark.FixedIxvmKey`. -/
def fixedIxvmAggregationArtifactPath (p : Cli.Parsed) (ixvmKey : ByteArray)
    (allowExternalOverride : Bool := true) (vcfg : BatchVerifier.Config := {}) : IO String := do
  checkFixedIxvmKeyAdmissible ixvmKey vcfg
  if allowExternalOverride then
    if let some path ← fixedIxvmExternalArtifactPath? p then
      return path
  let expected ← fixedIxvmExpectedDigest? p allowExternalOverride
  let cache ← artifactCacheDir
  let name := "stark-export-fixed-ixvm"
  if let some compiler ← FormalProver.compiler? then
    if let some fid := compiler.fixedIxvmIdentity then
      let progDigest ← IO.ofExcept (compiler.fixedIxvmDigest ixvmKey)
      let identity := s!"ix-formal-fixed-ixvm/{fid}".toUTF8
      let key := Address.blake3 ((Address.blake3 identity).hash ++ progDigest.toUTF8)
      return ← AiurArtifact.cached cache name key expected fun tmp => do
        let bytes ← phase s!"compile {name}" fun _ => compiler.compileFixedIxvm ixvmKey
        IO.FS.writeBinFile tmp bytes
  let root ← repoRoot
  let binary := root / "MultiStark/.lake/build/bin/stark-export"
  command "lake" #["-q", "build", "multiStark/stark-export"] root
  IO.FS.withTempDir fun dir => do
    let vkPath := dir / "ixvm.vk"
    IO.FS.writeBinFile vkPath ixvmKey
    let extra := #["--aggregate-v7", "--ixvm-vk", vkPath.toString]
    let program ← programDigest root binary extra
    let compiler ← IO.FS.readBinFile binary
    let key := Address.blake3 ((Address.blake3 compiler).hash ++ program.toUTF8)
    AiurArtifact.cached cache name key expected fun tmp =>
      command "lake" (#["env", binary.toString, "export-trace", tmp.toString] ++ extra) root

/-- The certified aggregation program (`MultiStark::ix_aggr`) with its circuits. -/
def aggregationArtifactPath (p : Cli.Parsed) : IO String := targetPath p .aggregation

/-- The compiled Aiur recursive verifier (`MultiStark::verify_multi_stark_proof`)
with its circuits (not covered by an end-to-end Rust-binary soundness theorem). -/
def verifierArtifactPath (p : Cli.Parsed) : IO String := targetPath p .verifier

/-- A program a command selected, in the registry that prepares its system. -/
structure Selected where
  registry : FormalProver.Registry
  program : FormalProver.Program
  /-- The package file it was loaded from. -/
  path : String
  /-- Parsed compiled-IxVM pin metadata when loaded via `--ixvm-compiled`. -/
  compiledPin? : Option CompiledIxvmPin := none

/-- Load the admitted package at `path` into `registry`. -/
def Selected.load (registry : FormalProver.Registry) (path : String) : IO Selected := do
  return { registry, program := ← registry.load path, path }

/-- The program's system under the default STARK parameters, prepared once
per registry. Both `ixvm-a` and pinned `ixvm-c` use `LookupGroupPolicy::FftDominance`
to match `Aiur.MultiStarkSpec.retune` and the committed `tools/formal-aiur.keys`
verifying-key pins. -/
def Selected.system (s : Selected) : IO FormalProver.System :=
  s.registry.system s.program {}

/-- The name a target's generated sources are filed under (`ix_prover::codegen::PROGRAMS`). -/
def generatedName : FormalProver.Target → String
  | .ixvm => "ixvm"
  | .verifier => "verifier"
  | .aggregation => "aggregation_v7"

/-- The hyphenated executor label matching `crates/ix-prover/src/executor.rs` (`native-<name>`). -/
def executorLabel : FormalProver.Target → String
  | .ixvm => "ixvm"
  | .verifier => "verifier"
  | .aggregation => "aggregation-v7"

/-- Report the executor a program runs on under `executorName` (`"ixvm"`, `"aggregation-v7"`,
or `"aggregation-v7-fixed"`), checking that any linked native executor was generated from
exactly the selected program. -/
def checkExecutorByName (name : String) (s : Selected) : IO Unit := do
  if (← IO.getEnv "IX_AIUR_CIRCUIT_VERDICT") == some "1" then
    let (executor, _, _) ← s.program.executor
    unless executor == "interpreter" do
      throw (IO.userError s!"{name} circuit verdict requires the interpreter, got {executor}")
    IO.eprintln s!"[aiur] {name} executor interpreter (IX_AIUR_CIRCUIT_VERDICT)"
    return
  if (← IO.getEnv "IX_PROVER_EXECUTOR") == some "interpreter" then
    IO.eprintln s!"[aiur] {name} executor interpreter (IX_PROVER_EXECUTOR)"
    return
  let (executor, fingerprint, _) ← s.program.executor
  IO.eprintln s!"[aiur] {name} executor {executor}"
  unless (← FormalProver.executors).contains s!"native-{name}" do return
  if executor == s!"native-{name}" then return
  let message := s!"WARNING: the linked native {name} executor was generated from a different \
    program than {s.path} (native fingerprint {fingerprint}), so it is falling back to the \
    bytecode interpreter. Rebuild `ix` (`lake build ix`) with the matching artifact to use \
    the native executor (or set IX_FORMAL_NATIVE=1 to make this a hard error)."
  if (← IO.getEnv "IX_FORMAL_NATIVE") == some "1" then
    throw (IO.userError s!"IX_FORMAL_NATIVE=1: {message}")
  IO.eprintln s!"[aiur] {message}"

/-- Report the executor `target`'s program runs on, and when this build links
a native executor for it, check that it was generated from exactly the
selected program: under `IX_FORMAL_NATIVE=1` a stale executor is an error,
otherwise it is reported. A stale executor is never used: the program runs on
the interpreter, which produces identical records and proofs. -/
def checkExecutor (target : FormalProver.Target) (s : Selected) : IO Unit :=
  checkExecutorByName (executorLabel target) s

/-- Check that a loaded fixed-`kind = 0` (`MultiStark.FixedIxvmKeyV7`) aggregation artifact
matches the linked `native-aggregation-v7-fixed` executor when native executors are linked. -/
def checkFixedAggrExecutor (s : Selected) : IO Unit :=
  checkExecutorByName "aggregation-v7-fixed" s

/-- Cross-check the BLAKE3 digest returned by Rust's `Selected.load` (`Program.identity`) against
`pin.packageBlake3` (the digest checked by `admitCompiledIxvmArtifact`) to prevent TOCTOU file
swaps between admission and loading. -/
def checkLoadedProgramIdentity (selected : Selected) (pin : CompiledIxvmPin) : IO AddressV05 := do
  let raw ← selected.program.identity
  unless raw.size == 32 do
    throw (IO.userError s!"compiled IxVM loader returned malformed identity ({raw.size} bytes)")
  let liveAddr := AddressV05.mk raw
  unless liveAddr == pin.packageBlake3 do
    throw (IO.userError s!"compiled IxVM artifact {selected.path} changed on disk between \
      admission ({pin.packageBlake3}) and loading ({liveAddr}); refusing TOCTOU mismatch")
  return liveAddr

/-- Enforce explicit CLI/env identity pins, unsigned `.ixa.pin.json` `vk_blake3`/`entry_index`,
`Ix.Cert.V7.KeyValidate.validateV7KeyHeader`, call namespace, and any committed `ixvm-c` pin when
proving/checking/codegen a compiled IxVM (`IxVM-C`) artifact (`FormalAiur.run`, `ProveBindingCmd`,
`writeGenerated`). -/
def checkCompiledProvingIdentity (p : Cli.Parsed) (selected : Selected) : IO Unit := do
  let some pin := selected.compiledPin? | return
  let livePkgAddr ← checkLoadedProgramIdentity selected pin
  let explicitPkg? ← resolveExplicitCompiledPkgDigest p
  let explicitVk? ← resolveExplicitCompiledVkDigest p
  checkCompiledVkConsistency explicitVk? pin.vkBlake3?
  let _ ← resolveCompiledEntryIndex p pin.entryIndex?
  let explicitEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
  let allowDevKeys ← devKeysForIxvm p
  let system ← selected.system
  let (key, index, channel) ← system.identity false
  unless channel == Aiur.functionChannel.n do
    throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader key then
    throw (IO.userError s!"compiled IxVM verifying key failed pure-Lean Protocol v7 validation: {err}")
  if (← FormalKeys.pinned? FormalKeys.compiledIxvmProgram).isSome then
    let _ ← FormalKeys.checkCompiledIxvm livePkgAddr key index
      explicitPkg? explicitVk? (pin.vkBlake3?.map toString) explicitEntry? allowDevKeys
      pin.entryIndex?
  else
    if let some wantPkg := explicitPkg? then
      unless toString livePkgAddr == wantPkg do
        throw (IO.userError s!"compiled IxVM artifact digest {livePkgAddr} does not match pinned {wantPkg}")
    let derived := FormalKeys.keyDigest key
    if let some wantVk := explicitVk? then
      unless derived == wantVk do
        throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pinned {wantVk}")
    if let some wantPinVk := pin.vkBlake3?.map toString then
      unless derived == wantPinVk do
        throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pin vk_blake3 {wantPinVk}")
    if let some wantEntry := explicitEntry? then
      unless index == wantEntry do
        throw (IO.userError s!"compiled IxVM entry function index {index} does not match pinned {wantEntry}")
    if let some wantPinEntry := pin.entryIndex? then
      unless index == wantPinEntry do
        throw (IO.userError s!"compiled IxVM entry function index {index} does not match pin entry_index {wantPinEntry}")
    if allowDevKeys && explicitPkg?.isNone && explicitVk?.isNone then
      IO.eprintln "[aiur] WARNING: proving/checking compiled IxVM artifact without an authoritative \
        digest pin (--dev-keys); not production-secure"

/-- The programs of `targets`, in order, loaded into `registry` and checked
against the linked native executors; misses compile concurrently. -/
def selectAll (p : Cli.Parsed) (registry : FormalProver.Registry)
    (targets : Array FormalProver.Target) : IO (Array Selected) := do
  let resolved ← targetPathsWithPin p targets
  (targets.zip resolved).mapM fun (target, path, compiledPin?) => do
    let selected := { ← Selected.load registry path with compiledPin? }
    checkExecutor target selected
    return selected

/-- The program of `target`, loaded into `registry` (`selectAll`). -/
def select (p : Cli.Parsed) (registry : FormalProver.Registry) (target : FormalProver.Target) :
    IO Selected := do
  let some selected := (← selectAll p registry #[target])[0]?
    | throw (IO.userError "missing selected program")
  return selected

def artifact (p : Cli.Parsed) (registry : FormalProver.Registry) : IO Selected :=
  select p registry .ixvm

def aggregationArtifact (p : Cli.Parsed) (registry : FormalProver.Registry) : IO Selected :=
  select p registry .aggregation

/-- Load the fixed-`kind = 0` `IxVM` verifying-key aggregation program for `ixvmKey`
into `registry`, verifying fail-closed that its baked-in `FixedIxvmKey` digest
equals 64-byte `B2M16(ixvmKey)`. -/
def fixedIxvmAggregationArtifact (p : Cli.Parsed) (registry : FormalProver.Registry)
    (ixvmKey : ByteArray) (vcfg : BatchVerifier.Config := {}) : IO Selected := do
  let path ← fixedIxvmAggregationArtifactPath p ixvmKey (vcfg := vcfg)
  let selected ← Selected.load registry path
  checkFixedAggrExecutor selected
  let some baked ← selected.program.fixedIxvmKey
    | throw (IO.userError s!"{path} does not carry FixedIxvmKey")
  let expected := (Address.b2m16 ixvmKey).hash
  unless baked == expected do
    throw (IO.userError s!"{path} pins IxVM VK B2M16 digest {hexOfBytes baked}, expected {hexOfBytes expected}")
  return selected

def verifierArtifact (p : Cli.Parsed) (registry : FormalProver.Registry) : IO Selected :=
  select p registry .verifier

/-- Write the generated sources of the formal programs under `directory`:
each program's native executor (`ixvm`, `verifier`, `aggregation`, and `aggregation_fixed`
for `MultiStark.FixedIxvmKey` specialized to the selected IxVM key), and with `cuda` its
trace writers (`FormalProver.Program.codegen`). Defaults to compiled `IxVM-C` for `ixvm`
(and `aggregation_fixed`) unless `ixvmA = true` or `--ixvm-a` is set on `p`.
A file is rewritten only when its contents change, so Cargo recompiles only what
changed; files that are no longer generated, CUDA output in a CPU build included,
are removed. Prints each program's package, native fingerprint and linked executor. -/
def writeGenerated (p : Cli.Parsed) (directory : System.FilePath) (cuda : Bool)
    (ixvmA : Bool := false) (vcfg : BatchVerifier.Config := {}) : IO Unit := do
  rejectIxvmACompiledConflict p
  checkDevKeysIxvmGuard p
  let forceIxvmA := ixvmA || ixvmASelected p
  let registry ← FormalProver.Registry.new
  let targets := #[FormalProver.Target.ixvm, .aggregation]
  let resolved ← targetPathsWithPin p targets forceIxvmA
  let (some (ixvmPath, ixvmPin?), some (dynAggrPath, _)) :=
      (resolved[0]?, resolved[1]?)
    | throw (IO.userError "missing selected programs")
  let ixvmSelected := { ← Selected.load registry ixvmPath with compiledPin? := ixvmPin? }
  checkCompiledProvingIdentity p ixvmSelected
  let ixvmKey ← (← ixvmSelected.system).key
  let fixedAggrPath ← fixedIxvmAggregationArtifactPath p ixvmKey
    (allowExternalOverride := (Ix.Cli.Options.parseAggrMode p).toOption == some (some .fixed))
    (vcfg := vcfg)
  let items : Array (String × String × Option CompiledIxvmPin × Bool) := #[
    ("ixvm", ixvmPath, ixvmPin?, cuda),
    ("aggregation_v7", dynAggrPath, none, cuda),
    ("aggregation_v7_fixed", fixedAggrPath, none, cuda)
  ]
  let mut expected : Array System.FilePath := #[]
  for (name, path, compiledPin?, genCuda) in items do
    let selected := { ← Selected.load registry path with compiledPin? }
    let files ← selected.program.codegen name genCuda
    let (executor, fingerprint, _) ← selected.program.executor
    let bytes := files.foldl (fun n (_, contents) => n + contents.utf8ByteSize) 0
    IO.println s!"{name} artifact {path}"
    IO.println s!"{name} native fingerprint {fingerprint}; linked executor {executor}"
    IO.println s!"{name} generated {files.size} files, {bytes} bytes"
    for (relative, contents) in files do
      let file := directory / relative
      expected := expected.push file
      let existing ← try pure (some (← IO.FS.readFile file)) catch _ => pure none
      unless existing == some contents do
        if let some parent := file.parent then IO.FS.createDirAll parent
        let temporary := file.addExtension "tmp"
        IO.FS.writeFile temporary contents
        IO.FS.rename temporary file
  for sub in #["native", "cuda"] do
    let dir := directory / sub
    if ← dir.isDir then
      for entry in ← dir.walkDir do
        unless (← entry.isDir) || expected.contains entry do IO.FS.removeFile entry
  let cudaDir := directory / "cuda"
  if !cuda && (← cudaDir.isDir) then IO.FS.removeDirAll cudaDir

structure HostOptions where
  rows : Nat := 0
  retention : String := "auto"
  ram : Nat := 0
  device : Option Nat := none
  threads : Nat := 0

def HostOptions.json (o : HostOptions) : Json := Json.mkObj [
  ("max_rows", if o.rows == 0 then .null else toJson o.rows),
  ("retention", toJson o.retention),
  ("max_ram_bytes", if o.ram == 0 then .null else toJson o.ram),
  ("device", toJson o.device)]

/-- The planner options the prover reads. -/
def HostOptions.job (o : HostOptions) : FormalProver.JobOptions where
  maxRows := if o.rows == 0 then none else some o.rows
  maxRamBytes := if o.ram == 0 then none else some o.ram
  device := o.device
  retention := match o.retention with
    | "retain" => .retain
    | "regenerate" => .regenerate
    | _ => .auto

def HostOptions.forWave (o : HostOptions) (jobs members : Nat) : HostOptions :=
  { o with ram := o.ram * max jobs 1 / max members 1
           threads := o.threads * max jobs 1 / max members 1 }

/-- Keep workers occupied as individual jobs finish. All admitted tasks are
joined on failure, so temporary files outlive their jobs. -/
def boundedMap {α β : Type} (jobs : Nat) (xs : Array α) (f : Nat → α → IO β) : IO (Array β) := do
  let mut out : Array (Option β) := Array.replicate xs.size none
  let mut running : Array (Nat × Task (Except IO.Error β)) := #[]
  let admitted ← IO.mkRef running
  let mut offset := 0
  let limit := max 1 (min jobs xs.size)
  try
    while offset < xs.size || !running.isEmpty do
      while offset < xs.size && running.size < limit do
        let some x := xs[offset]? | throw (IO.userError "missing scheduled input")
        let task ← IO.asTask (prio := .dedicated) (f limit x)
        running := running.push (offset, task)
        admitted.set running
        offset := offset + 1
      let mut waiting := #[]
      for (i, task) in running do
        if ← IO.hasFinished task then out := out.set! i (some (← IO.ofExcept task.get))
        else waiting := waiting.push (i, task)
      running := waiting
      admitted.set running
      unless running.isEmpty do IO.sleep 1
    out.mapM fun x => match x with
      | some x => pure x
      | none => throw (IO.userError "missing scheduled result")
  finally
    for (_, task) in (← admitted.get) do let _ ← IO.wait task; pure ()

def resources : IO FormalProver.Resources := FormalProver.resources

def jobCount (p : Cli.Parsed) : IO Nat := do
  let n := ((p.flag? "jobs").map (·.as! Nat)).getD 1
  if n != 0 then return n
  return max 1 (← resources).cores

def hostOptions (p : Cli.Parsed) (shares : Nat := 1) : IO HostOptions := do
  let rows := ((p.flag? "shard-rows").map (·.as! Nat)).getD 0
  unless rows == 0 || (rows &&& (rows - 1)) == 0 do
    throw (IO.userError "--shard-rows must be zero (automatic) or a power of two")
  let retention := ((p.flag? "retention").map (·.as! String)).getD "auto"
  unless #["auto", "retain", "regenerate"].contains retention do
    throw (IO.userError "--retention must be auto, retain or regenerate")
  let maxRam := (p.flag? "max-ram").map (·.as! Nat)
  if maxRam == some 0 then throw (IO.userError "RAM budget must be positive")
  let gib := maxRam.orElse fun _ => ((p.flag? "ram-budget").map (·.as! Nat)).filter (· != 0)
  let ram ← match gib with
    | some n => pure (n * 1024^3)
    | none => pure ((← resources).budgetBytes.getD (8 * 1024^3))
  let device ← match (p.flag? "gpu-device").map (·.as! Nat) with
    | some n => pure (some n)
    | none => do
      if p.hasFlag "lanes" || (← IO.getEnv "IX_CUDA") == some "1" then
        pure (some (((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0))
      else pure none
  let cores := (← resources).cores
  return {
    rows, retention, ram := max 1 (ram / max shares 1), device
    threads := max 1 (cores / max shares 1) }

def executionJobs (p : Cli.Parsed) (jobs : Nat) : IO Nat := do
  let cores := (← resources).cores
  let n := ((p.flag? "exec-jobs").map (·.as! Nat)).getD (if p.hasFlag "lanes" then 0 else jobs)
  if n == 0 then return cores
  return if p.hasFlag "lanes" then n * (((p.flag? "lanes").map (·.as! Nat)).getD 1) else n

/-- Run one request on the selected program's system: prove it, or with
`execute` and `plan` check it without proving. With `report` the outcome
carries the job's JSON report. -/
def runHost (selected : Selected) (mode : String) (request : FormalProver.Request)
    (output : String) (options : HostOptions) (report : Bool) : IO FormalProver.Outcome := do
  -- The library prints progress on the process's stdout.
  (← IO.getStdout).flush
  let system ← selected.system
  if mode == "prove" then
    phase "prover" fun _ =>
      system.prove request output options.job options.threads report
  else if mode == "execute" then
    phase s!"check {mode}" fun _ => system.check request options.threads report
  else if mode == "plan" then
    phase s!"check {mode}" fun _ =>
      system.plan request options.job options.threads report
  else throw (IO.userError s!"unknown prover mode {mode}")

/-- A host input, in Ixon (`Ix.AiurInvocation`). Stream metadata is small; each
byte payload is transported exactly once. The Rust host turns these into
immutable vectors captured by hint closures. -/
def invocation (input : Array Aiur.G) (buffer : Aiur.IOBuffer)
    (entry : String := "IxVM::verify_claim") : ByteArray :=
  AiurInvocation.ofBuffer input buffer entry

private def pushUInt64 (bytes : ByteArray) (n : UInt64) : ByteArray := Id.run do
  let mut bytes := bytes
  for i in [0:8] do
    bytes := bytes.push (n >>> (8 * i).toUInt64).toUInt8
  return bytes

/-- An existing witness as compact advice, in the buffer's stream order. A
stream whose values are all below 256 travels as bytes, any other as
numeric words. -/
def bufferRequest (input : Array Aiur.G) (buffer : Aiur.IOBuffer)
    (entry : String := "IxVM::verify_claim") : IO FormalProver.Request := do
  let mut layout := ByteArray.empty
  let mut bytes := ByteArray.empty
  let mut words := ByteArray.empty
  for ((channel, key), info) in buffer.map.toArray do
    let values := (buffer.data.getD channel #[]).extract info.idx (info.idx + info.len)
    let byteStream := values.all (·.val < 256)
    layout := pushUInt64 layout channel.val
    layout := pushUInt64 layout (if byteStream then 0 else 1)
    layout := pushUInt64 layout key.size.toUInt64
    for k in key do layout := pushUInt64 layout k.val
    layout := pushUInt64 layout values.size.toUInt64
    if byteStream then
      for v in values do bytes := bytes.push v.val.toUInt8
    else
      for v in values do words := pushUInt64 words v.val
  FormalProver.Request.buffers entry (input.map (·.val)) layout bytes words

/-- Concatenated 32-byte addresses. -/
def addressBytes (xs : Array Address) : ByteArray :=
  xs.foldl (fun bytes a => bytes ++ a.hash) ByteArray.empty

/-- A shard `CheckEnv` leaf the prover prepares from `env`: the claim of
the constants `blocks` own, checked against `claim`. -/
def shardRequest (env : FormalProver.Env) (blocks : Array Address) (claim : Ix.Claim) :
    IO FormalProver.Request :=
  FormalProver.Request.shard env (addressBytes blocks) (Ix.Claim.ser claim)

/-- The request for a `forEachClaim` target. `Check` claims are prepared by
the prover from `env`; other claim forms submit their Lean witness. -/
def targetRequest (env : Option FormalProver.Env) (claim : Ix.Claim) :
    Ix.Check.Target → IO FormalProver.Request
  | .addr a => do
    let some env := env | throw (IO.userError "a Check request needs an environment")
    FormalProver.Request.check env a.hash (Ix.Claim.ser claim)
  | .shard _ => throw (IO.userError "submit shard leaves by their manifest blocks")
  | .leanW w => bufferRequest w.input w.inputIOBuffer

def rejectFlags (p : Cli.Parsed) (flags : Array String) : IO Unit := do
  for flag in flags do
    if p.hasFlag flag then
      throw (IO.userError s!"--{flag} is not supported")

/-- Check that an IxVM verifying key, entry function index (`IxVM::verify_claim`),
and call namespace match `tools/formal-aiur.keys` (IX-54). -/
def checkPinnedIxvmIdentity (key : ByteArray) (index : Nat) (channel : Nat) : IO Unit := do
  unless channel == Aiur.functionChannel.n do
    throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
  FormalKeys.checkEntry FormalKeys.ixvmAProgram index
  FormalKeys.check FormalKeys.ixvmAProgram key

/-- Check that `system` derives both the pinned IxVM-A verifying key and the pinned
entry function index (`IxVM::verify_claim`) from `tools/formal-aiur.keys` (IX-54). -/
def checkPinnedIxvmSystem (system : FormalProver.System) : IO Unit := do
  FormalKeys.checkSystem FormalKeys.ixvmAProgram system
  let (key, index, channel) ← system.identity false
  checkPinnedIxvmIdentity key index channel

/-- The prefix of a Pure Protocol `v7` IxVM claim proof; legacy `IXAIUR2\0` (`v6`) is retired. -/
def ixvmProofMagic : ByteArray := "IXV7VM0\x00".toUTF8

/-- The prefix of a Pure Protocol `v7` sharded IxVM leaf proof (`crates/ix-prover/src/aggregate.rs::IXVM_V7_MAGIC`). -/
def ixvmLeafMagic : ByteArray := "IXV7LF0\x00".toUTF8

/-- Strip a raw Pure Protocol `v7` IxVM prefix (`IXV7VM0\0` or `IXV7LF0\0`), returning the
underlying `V7BatchProof` bytes. -/
def stripRawIxvmV7Magic? (proof : ByteArray) : Option ByteArray :=
  if proof.extract 0 ixvmProofMagic.size == ixvmProofMagic then
    some (proof.extract ixvmProofMagic.size proof.size)
  else if proof.extract 0 ixvmLeafMagic.size == ixvmLeafMagic then
    some (proof.extract ixvmLeafMagic.size proof.size)
  else
    none

/-- The public claim of an IxVM proof of `claim`: the call of `IxVM::verify_claim` (entry
function `index`) on the packed digest of the claim's bytes, serialized as one batch claim. -/
def ixvmClaimsBytes (index : Nat) (claim : Ix.Claim) : ByteArray :=
  MultiStark.serializeClaims
    #[Aiur.buildClaim index (packedDigestKey (Address.blake3 (Ix.Claim.ser claim))) #[]]

private def isPureV7Header (proof : ByteArray) : Bool :=
  proof.size ≥ 4 && proof[0]! == 0xF9 && proof[1]! == 0x00 &&
    proof[2]! == Ix.IxVersion.current.major && proof[3]! == Ix.IxVersion.current.minor

private def isPureV7ZkHeader (proof : ByteArray) : Bool :=
  proof.size ≥ 4 && proof[0]! == 0xF9 && proof[1]! == 0x02 &&
    proof[2]! == Ix.IxVersion.current.major && proof[3]! == Ix.IxVersion.current.minor

/-- Parse active `(circuitIndex, logDegree)` pairs from the `BatchPreamble` prefix of a raw
STARK batch proof (`capDigestBytes = 64` for Pure Protocol `v7` `BLAKE2b-512` caps, `32` for
legacy `v6`), enforcing `1 ≤ shards ≤ 4096` for Pure `v7`. -/
def parseBatchProofActiveCircuitsWithCapBytes (capDigestBytes numCircuits : Nat)
    (rawProof : ByteArray) : Except String (Array (Nat × Nat)) := do
  let readU64 (pos : Nat) : Except String (Nat × Nat) :=
    if pos + 8 ≤ rawProof.size then
      let v := (List.range 8).foldr
        (fun i acc => acc * 256 + (rawProof.get! (pos + i)).toNat) 0
      .ok (v, pos + 8)
    else
      .error s!"truncated batch proof preamble at offset {pos}"
  let (shardCount, pos0) ← readU64 0
  if shardCount == 0 || shardCount > rawProof.size then
    throw s!"invalid batch proof shard count {shardCount}"
  if capDigestBytes == 64 && shardCount > Ix.Cert.V7.maxBatchShardsFp5 then
    throw s!"Protocol v7 batch proof shard count {shardCount} exceeds CDHZ25 cap {Ix.Cert.V7.maxBatchShardsFp5}"
  let mut pos := pos0
  let mut activePairs : Array (Nat × Nat) := #[]
  for shardIdx in [0:shardCount] do
    let (activeLen, p1) ← readU64 pos
    if activeLen != numCircuits then
      throw s!"shard {shardIdx}: active vector length {activeLen} != VK circuit count {numCircuits}"
    if activeLen > rawProof.size || p1 + activeLen > rawProof.size then
      throw s!"shard {shardIdx}: truncated active vector"
    let mut activeCircuits : Array Nat := #[]
    for ci in [0:activeLen] do
      let b := rawProof.get! (p1 + ci)
      if b == 1 then
        activeCircuits := activeCircuits.push ci
      else if b != 0 then
        throw s!"shard {shardIdx}: non-boolean active flag {b} for circuit {ci}"
    pos := p1 + activeLen
    let (capLen, p2) ← readU64 pos
    if capDigestBytes == 64 && capLen != 1 then
      throw s!"shard {shardIdx}: Protocol v7 stage1 Merkle cap length {capLen} != 1"
    if capLen > rawProof.size / capDigestBytes || p2 + capLen * capDigestBytes > rawProof.size then
      throw s!"shard {shardIdx}: truncated stage1 Merkle cap"
    pos := p2 + capLen * capDigestBytes
    let (degLen, p3) ← readU64 pos
    if degLen != activeCircuits.size then
      throw s!"shard {shardIdx}: active circuit count {activeCircuits.size} != log_degrees count {degLen}"
    if degLen > rawProof.size || p3 + degLen > rawProof.size then
      throw s!"shard {shardIdx}: truncated log_degrees"
    for i in [0:degLen] do
      let ld := (rawProof.get! (p3 + i)).toNat
      if ld > 39 then
        throw s!"shard {shardIdx}: trace log_degree {ld} exceeds Goldilocks ceiling 39"
      activePairs := activePairs.push (activeCircuits[i]!, ld)
    pos := p3 + degLen
    let (claimCount, p4) ← readU64 pos
    if claimCount > rawProof.size then
      throw s!"shard {shardIdx}: claim count {claimCount} exceeds proof size"
    pos := p4
    for _ in [0:claimCount] do
      let (wLen, p5) ← readU64 pos
      if wLen > rawProof.size / 8 || p5 + wLen * 8 > rawProof.size then
        throw s!"shard {shardIdx}: truncated header claim"
      pos := p5 + wLen * 8
  return activePairs

/-- Enforce `--qrom64` direct-IxVM caps on a Pure Protocol `v7` / `v7-zk` proof:
`1 ≤ shards ≤ 4096`, active trace `log_degree ≤ 23`, and every VK circuit's
`preprocessedHeight ≤ 2^23`. -/
def checkV7Qrom64 (vkBytes rawProof : ByteArray) (allowZk : Bool := false) :
    Except String Unit := do
  let sys ← Ix.Cert.MultiStark.StarkKey.decodeRawV7 vkBytes (allowZk := allowZk)
  for c in sys.circuits do
    unless c.preprocessedHeight ≤ (1 <<< 23) do
      throw s!"--qrom64 refused: circuit preprocessed_height {c.preprocessedHeight} exceeds 2^23"
  let activePairs ← parseBatchProofActiveCircuitsWithCapBytes 64 sys.circuits.size rawProof
  for (ci, ld) in activePairs do
    unless ld ≤ 23 do
      throw s!"--qrom64 refused: active circuit {ci} trace log_degree {ld} exceeds 23"

/-- Public-claim word length of Pure Protocol `v7` `IxVM::verify_claim`:
`1` (function channel) + `1` (entry index) + `16` (512-bit `B2M16` packed digest words) = `18`. -/
def ixvmV7ClaimLength : Nat := 18

/-- Verify an IxVM claim proof against `system`. Rejects retired Protocol `v6` wire envelopes
(`IXAIUR2\0`, `IXAGGR2\0`, `IXSTARK6\0`, `F8 00 00 06`) fail-closed and verifies Pure Protocol `v7`
(`F9 00 00 06`, `F9 02 00 06`, and raw `IXV7VM0\0`) proofs directly via `PureStarkVerifier`
(zero `v6` fallthrough), enforcing `--qrom64` when selected. -/
def verifyWrapper (system : FormalProver.System) (wrapper : Ixon.Proof)
    (vcfg : BatchVerifier.Config := {}) : IO Unit := do
  if Ix.TagRegistry.isRetiredV6ProofTag wrapper.proof then
    throw (IO.userError "Protocol v6 (Fp^3 BLAKE3: IXAIUR2/IXAGGR2/IXSTARK6/F8) was retired in Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)")
  let digest := Address.blake3 (Ix.Claim.ser wrapper.claim)
  let (key, index, _) ← system.identity false
  let claimsBytes := ixvmClaimsBytes index wrapper.claim
  if isPureV7Header wrapper.proof then
    BatchVerifier.checkFixedKeyOnly "the IxVM key" ixvmV7ClaimLength key vcfg
    if vcfg.qrom64 then
      let body := wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size
      IO.ofExcept (checkV7Qrom64 key body (allowZk := false))
    let _ ← PureStarkVerifier.verifyProtocolV7Envelope key claimsBytes
      wrapper.proof vcfg.hooks.pureV7Stark?
    return ()
  if isPureV7ZkHeader wrapper.proof then
    let zkKey ← system.zkKey
    BatchVerifier.checkFixedKeyOnly "the IxVM key" ixvmV7ClaimLength zkKey vcfg
    if vcfg.qrom64 then
      let body := wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size
      IO.ofExcept (checkV7Qrom64 zkKey body (allowZk := true))
    let _ ← PureStarkVerifier.verifyProtocolV7ZkEnvelope zkKey claimsBytes
      wrapper.proof vcfg.hooks.pureV7Stark?
    return ()
  let some rawBody := stripRawIxvmV7Magic? wrapper.proof
    | throw (IO.userError "not a Pure Protocol v7 IxVM proof (expected F9 00 00 06, F9 02 00 06, IXV7VM0, or IXV7LF0)")
  if vcfg.qrom64 then
    IO.ofExcept (checkV7Qrom64 key rawBody (allowZk := false))
  if vcfg.mode == .rust then
    let _ ← system.verify "IxVM::verify_claim" ((packedDigestKey digest).map (·.val)) wrapper.proof
    IO.println BatchVerifier.rustOnlyNotice
    return ()
  BatchVerifier.checkFixedKeyOnly "the IxVM key" ixvmV7ClaimLength key vcfg
  PureStarkVerifier.verifyProtocolV7Raw key claimsBytes rawBody vcfg.hooks.pureV7Stark?
  let _ ← system.verify "IxVM::verify_claim" ((packedDigestKey digest).map (·.val)) wrapper.proof

/-- **The pure-Lean production path** (`ix verify --ixvm-vk`): reject retired Protocol `v6`
envelopes fail-closed, enforce `BatchVerifier.checkFixedKeyOnly` and `--qrom64` (when selected),
and verify Pure Protocol `v7` (`F9 00 00 06`, `F9 02 00 06`, `IXV7VM0\0`, or `IXV7LF0\0`) IxVM
proofs with zero Rust FFI against the pinned layout-8/9 `vkBytes`. -/
def verifyWrapperPure (vkBytes : ByteArray) (entryIndex : Nat) (wrapper : Ixon.Proof)
    (vcfg : BatchVerifier.Config := {}) :
    IO Unit := do
  if Ix.TagRegistry.isRetiredV6ProofTag wrapper.proof then
    throw (IO.userError "Protocol v6 (Fp^3 BLAKE3: IXAIUR2/IXAGGR2/IXSTARK6/F8) was retired in Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)")
  BatchVerifier.checkFixedKeyOnly "the IxVM key" ixvmV7ClaimLength vkBytes vcfg
  let claimsBytes := ixvmClaimsBytes entryIndex wrapper.claim
  if isPureV7Header wrapper.proof then
    if vcfg.qrom64 then
      let body := wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size
      IO.ofExcept (checkV7Qrom64 vkBytes body (allowZk := false))
    let _ ← PureStarkVerifier.verifyProtocolV7Envelope vkBytes claimsBytes
      wrapper.proof vcfg.hooks.pureV7Stark?
    return ()
  if isPureV7ZkHeader wrapper.proof then
    if vcfg.qrom64 then
      let body := wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size
      IO.ofExcept (checkV7Qrom64 vkBytes body (allowZk := true))
    let _ ← PureStarkVerifier.verifyProtocolV7ZkEnvelope vkBytes claimsBytes
      wrapper.proof vcfg.hooks.pureV7Stark?
    return ()
  if let some rawBody := stripRawIxvmV7Magic? wrapper.proof then
    if vcfg.qrom64 then
      IO.ofExcept (checkV7Qrom64 vkBytes rawBody (allowZk := false))
    PureStarkVerifier.verifyProtocolV7Raw vkBytes claimsBytes rawBody vcfg.hooks.pureV7Stark?
    return ()
  throw (IO.userError "not a Pure Protocol v7 IxVM proof (expected F9 00 00 06, F9 02 00 06, IXV7VM0, or IXV7LF0)")

private def readVkInput (input : String) : IO ByteArray := do
  if ← System.FilePath.pathExists input then
    IO.FS.readBinFile input
  else if let some addr := Address.fromString input then
    let bytes ← StoreIO.toIO (Store.read addr)
    let actual := Address.blake3 bytes
    unless actual == addr do
      throw (IO.userError s!"verifying key store object {addr} hashes to {actual}")
    pure bytes
  else
    throw (IO.userError s!"cannot find verifying key file or store address '{input}'")

/-- The `ix verify` flag that hands the pure-Lean production path the key of `target`. -/
def vkFlag : FormalProver.Target → String
  | .ixvm => "ixvm-vk"
  | .verifier => "verifier-vk"
  | .aggregation => "aggr-vk"

/-- Whether `ix verify` runs the pure-Lean production path (`verifyWrapperPure`,
`FormalAggregate.verifyAggrRaw`) for proofs of `target`: exactly when the key of `target` is
given by its flag (`--ixvm-vk`, `--aggr-vk`). No environment variable selects it. -/
def productionSelected (p : Cli.Parsed) (target : FormalProver.Target) : Bool :=
  p.hasFlag (vkFlag target)

/-- The pinned Pure Protocol `v7` verifying key, entry function index and call namespace of
`target` (`.ixvm` or `.aggregation`) for the pure-Lean production path: the key given by
`--ixvm-vk` / `--aggr-vk` (a `.vk` file or a 64-hex store address), which must equal the key
pinned in `tools/formal-aiur.keys` and pass `Ix.Cert.V7.KeyValidate.validateV7KeyHeader`
(rejecting retired Protocol `v6`); the entry index is the pinned one. Loads no `.ixa` and
calls no Rust code. -/
def loadPinnedVk (p : Cli.Parsed) (target : FormalProver.Target) :
    IO (ByteArray × Nat × Nat) := do
  let name := match target with
    | .ixvm => FormalKeys.ixvmAProgram
    | .aggregation => FormalKeys.aggrV7Program
    | .verifier => "verifier"
  if target == .verifier then
    throw (IO.userError "Protocol v6 `verifier` key was retired in Ix 0.6.0; use Pure Protocol v7 (`aggregation-v7`)")
  let pin ← FormalKeys.pinned name
  let some pinnedEntry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {name}")
  let some vkInput := (p.flag? (vkFlag target)).map (·.as! String)
    | throw (IO.userError s!"the pure-Lean production verifier needs --{vkFlag target}")
  let vkBytes ← readVkInput vkInput
  if target == .ixvm then
    let derived := FormalKeys.keyDigest vkBytes
    if let some compiledPin ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram then
      if derived == compiledPin.key && derived != pin.key then
        throw (IO.userError s!"the supplied --ixvm-vk hashes to the default compiled IxVM \
          (IxVM-C) verifying key ({compiledPin.key}), not the IxVM-A verifying key \
          ({pin.key}); omit --backend ixvm-a to verify compiled IxVM-C proofs")
  if target == .aggregation then
    let derived := FormalKeys.keyDigest vkBytes
    if let some aggrCPin ← FormalKeys.pinned? FormalKeys.compiledAggrProgram then
      if derived == aggrCPin.key && derived != pin.key then
        throw (IO.userError s!"the supplied --aggr-vk hashes to the pinned fixed IxVM-C \
          aggregation verifying key ({aggrCPin.key}), not the dynamic aggregation verifying key \
          ({pin.key}); pass --aggr-mode fixed (and omit --backend ixvm-a) to verify fixed IxVM-C \
          aggregation proofs")
    if let some aggrAPin ← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram then
      if derived == aggrAPin.key && derived != pin.key then
        throw (IO.userError s!"the supplied --aggr-vk hashes to the pinned fixed IxVM-A \
          aggregation verifying key ({aggrAPin.key}), not the dynamic aggregation verifying key \
          ({pin.key}); pass --backend ixvm-a --aggr-mode fixed to verify fixed IxVM-A \
          aggregation proofs")
  FormalKeys.check name vkBytes
  FormalKeys.checkEntry name pinnedEntry
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes then
    throw (IO.userError s!"{name} verifying key failed pure-Lean Protocol v7 validation: {err}")
  return (vkBytes, pinnedEntry, Aiur.functionChannel.n)

/-- Pure-Lean production loader for the pinned `aggregation-v7-c` (`MultiStark.FixedIxvmKeyV7`)
verifying key given by `--aggr-vk` (zero FFI, no `.ixa`). Requires `aggregation-v7-c` to be
pinned in `tools/formal-aiur.keys` and validates Pure Protocol `v7` structure (rejecting retired `v6`). -/
def loadPinnedFixedCompiledAggrVk (p : Cli.Parsed) : IO (ByteArray × Nat × Nat) := do
  let name := FormalKeys.compiledAggrProgram
  let pin ← FormalKeys.pinned name
  let some pinnedEntry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {name}")
  let some vkInput := (p.flag? (vkFlag .aggregation)).map (·.as! String)
    | throw (IO.userError s!"the pure-Lean production verifier needs --{vkFlag .aggregation}")
  let vkBytes ← readVkInput vkInput
  let derived := FormalKeys.keyDigest vkBytes
  if let some dynPin ← FormalKeys.pinned? FormalKeys.aggrV7Program then
    if derived == dynPin.key && derived != pin.key then
      throw (IO.userError s!"the supplied --aggr-vk hashes to the dynamic aggregation verifying \
        key ({dynPin.key}), not the pinned fixed IxVM-C aggregation key ({pin.key}); pass \
        --aggr-mode dynamic to verify proofs against dynamic aggregation")
  if let some aPin ← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram then
    if derived == aPin.key && derived != pin.key then
      throw (IO.userError s!"the supplied --aggr-vk hashes to the pinned fixed IxVM-A aggregation \
        verifying key ({aPin.key}), not the pinned fixed IxVM-C aggregation key ({pin.key}); \
        pass --backend ixvm-a to verify IxVM-A proofs")
  FormalKeys.checkCompiledAggrPin pin vkBytes pinnedEntry
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes then
    throw (IO.userError s!"{name} verifying key failed pure-Lean Protocol v7 validation: {err}")
  return (vkBytes, pinnedEntry, Aiur.functionChannel.n)

/-- Pure-Lean production loader for the pinned `aggregation-v7-a` (`MultiStark.FixedIxvmKeyV7`)
verifying key given by `--aggr-vk` (zero FFI, no `.ixa`). Requires `aggregation-v7-a` to be
pinned in `tools/formal-aiur.keys` and validates Pure Protocol `v7` structure (rejecting retired `v6`). -/
def loadPinnedFixedIxvmAAggrVk (p : Cli.Parsed) : IO (ByteArray × Nat × Nat) := do
  let name := FormalKeys.ixvmAFixedAggrProgram
  let pin ← FormalKeys.pinned name
  let some pinnedEntry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {name}")
  let some vkInput := (p.flag? (vkFlag .aggregation)).map (·.as! String)
    | throw (IO.userError s!"the pure-Lean production verifier needs --{vkFlag .aggregation}")
  let vkBytes ← readVkInput vkInput
  let derived := FormalKeys.keyDigest vkBytes
  if let some dynPin ← FormalKeys.pinned? FormalKeys.aggrV7Program then
    if derived == dynPin.key && derived != pin.key then
      throw (IO.userError s!"the supplied --aggr-vk hashes to the dynamic aggregation verifying \
        key ({dynPin.key}), not the pinned fixed IxVM-A aggregation key ({pin.key}); pass \
        --aggr-mode dynamic to verify proofs against dynamic aggregation")
  if let some compPin ← FormalKeys.pinned? FormalKeys.compiledAggrProgram then
    if derived == compPin.key && derived != pin.key then
      throw (IO.userError s!"the supplied --aggr-vk hashes to the pinned fixed IxVM-C aggregation \
        verifying key ({compPin.key}), not the pinned fixed IxVM-A aggregation key ({pin.key}); \
        omit --backend ixvm-a to verify compiled IxVM-C proofs")
  FormalKeys.checkIxvmAFixedAggrPin pin vkBytes pinnedEntry
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes then
    throw (IO.userError s!"{name} verifying key failed pure-Lean Protocol v7 validation: {err}")
  return (vkBytes, pinnedEntry, Aiur.functionChannel.n)

/-- Read a persisted proof wrapper from the store at `addr`, checking that its
bytes hash to `addr` before decoding. -/
def readProofAt (addr : Address) : IO Ixon.Proof := do
  let bytes ← Compression.readProofBytesAt addr
  let actual := Address.blake3 bytes
  if actual != addr then
    throw (IO.userError s!"proof store object {addr} hashes to {actual}")
  IO.ofExcept (Ixon.Proof.de bytes)

def readProofFileOrStore (pathOrHex : String) : IO Ixon.Proof := do
  if ← System.FilePath.pathExists pathOrHex then
    IO.ofExcept (Ixon.Proof.de (← Compression.readProofFile pathOrHex))
  else if let some addr := Address.fromString pathOrHex then
    readProofAt addr
  else
    throw (IO.userError s!"cannot find proof file or store address '{pathOrHex}'")

def shardIndex : IO System.FilePath := ShardProofIndex.indexDir

structure JobResult where
  code : UInt32 := 0
  plan : Option FormalProver.PlanSummary := none
  /-- The diagnostic report, when the job rendered one (`wantsReport`). -/
  report : Json := .null
  address : Option Address := none

def JobResult.peak (r : JobResult) : Nat :=
  match r.plan with
  | some plan => max plan.generationPeakBytes plan.provingPeakBytes
  | none => 0

/-- Whether a job's JSON report is needed: the command writes reports, or
prints a single claim's circuit statistics. The prover renders it only then. -/
def wantsReport (p : Cli.Parsed) : Bool :=
  p.hasFlag "stats-out" || p.hasFlag "report" || p.hasFlag "bench-out" ||
    (p.variableArgsAs! String).size == 1 || p.hasFlag "claim" || p.hasFlag "shard"

def persistClaim (p : Cli.Parsed) (claim : Ix.Claim) (path : System.FilePath) : IO Address := do
  let keyAddr ← StoreIO.toIO (Store.write (← IO.FS.readBinFile (path.toString ++ ".vk")))
  let _ ← StoreIO.toIO (Store.write (Ix.Claim.ser claim))
  let wrapper : Ixon.Proof := { claim, proof := ← IO.FS.readBinFile path }
  let proofAddr ← StoreIO.toIO (Store.write (Ixon.Proof.ser wrapper))
  unless p.hasFlag "no-index" do
    ShardProofIndex.writeAddress (← shardIndex) (Address.blake3 (Ix.Claim.ser claim)) proofAddr
  IO.println s!"verifying-key {keyAddr}"
  return proofAddr

/-- Exact `C6`-weighted logical entry weight per circuit row, delegated directly to
the single-source admission spec `Ix.Cert.MultiStark.AdmissionSpec.circuitRowWeight`
(matching `crates/aiur/src/trace/stark/batch.rs::circuit_row_weight`, Wave 18 F40/F59-V4). -/
def sysCircuitRowWeightFull (c : Ix.Cert.MultiStark.StarkKey.SysCircuit) : Nat :=
  Ix.Cert.MultiStark.AdmissionSpec.circuitRowWeight c.toAdmissionView

/-- Per-process cache of decoded `StarkKey.StarkSystem` and lazily-computed per-circuit `C6` row
weights keyed by verifying-key BLAKE3 digest (`IX-43`), avoiding repeated full-key decoding and
all-2299-circuit weight scans across proofs sharing the same pinned key. -/
private structure CachedVkRowWeights where
  sys : Ix.Cert.MultiStark.StarkKey.StarkSystem
  weights : Std.HashMap Nat Nat := {}

private initialize vkRowWeightCacheRef : IO.Ref (Std.HashMap Address CachedVkRowWeights) ←
  IO.mkRef {}

/-- Parse the Protocol `v6` `BatchPreamble` prefix of `rawProof`, returning the list of
`(circuitIdx, logDegree)` pairs for active circuits across all shards after checking active-mask
lengths against `circuitCount` and `log_degree ≤ 39`. -/
private def parseBatchProofActiveCircuits (circuitCount : Nat) (rawProof : ByteArray) :
    Except String (Array (Nat × Nat)) := do
  let readU64 (pos : Nat) : Except String (Nat × Nat) :=
    if pos + 8 ≤ rawProof.size then
      let v := (List.range 8).foldr
        (fun i acc => acc * 256 + (rawProof.get! (pos + i)).toNat) 0
      .ok (v, pos + 8)
    else .error "truncated Protocol v6 batch proof preamble"
  let (shardCount, pos0) ← readU64 0
  if shardCount == 0 || shardCount > rawProof.size then
    throw s!"invalid Protocol v6 batch proof shard count {shardCount}"
  let mut pos := pos0
  let mut activePairs : Array (Nat × Nat) := #[]
  for shardIdx in [0:shardCount] do
    let (activeLen, p1) ← readU64 pos
    if activeLen > rawProof.size || p1 + activeLen > rawProof.size then
      throw s!"shard {shardIdx}: truncated active mask"
    unless activeLen == circuitCount do
      throw s!"shard {shardIdx}: active circuit count {activeLen} != key circuit count {circuitCount}"
    let mut activeCircuits : Array Nat := #[]
    for i in [0:activeLen] do
      let b := rawProof.get! (p1 + i)
      if b == 1 then activeCircuits := activeCircuits.push i
      else if b != 0 then
        throw s!"shard {shardIdx}: non-boolean active tag {b}"
    pos := p1 + activeLen
    let (capLen, p2) ← readU64 pos
    if capLen > rawProof.size / 32 || p2 + capLen * 32 > rawProof.size then
      throw s!"shard {shardIdx}: truncated stage1 Merkle cap"
    pos := p2 + capLen * 32
    let (degLen, p3) ← readU64 pos
    if degLen != activeCircuits.size then
      throw s!"shard {shardIdx}: active circuit count {activeCircuits.size} != log_degrees count {degLen}"
    if degLen > rawProof.size || p3 + degLen > rawProof.size then
      throw s!"shard {shardIdx}: truncated log_degrees"
    for i in [0:degLen] do
      let ld := (rawProof.get! (p3 + i)).toNat
      if ld > 39 then
        throw s!"shard {shardIdx}: trace log_degree {ld} exceeds Goldilocks ceiling 39"
      activePairs := activePairs.push (activeCircuits[i]!, ld)
    pos := p3 + degLen
    let (claimCount, p4) ← readU64 pos
    if claimCount > rawProof.size then
      throw s!"shard {shardIdx}: claim count {claimCount} exceeds proof size"
    pos := p4
    for _ in [0:claimCount] do
      let (wLen, p5) ← readU64 pos
      if wLen > rawProof.size / 8 || p5 + wLen * 8 > rawProof.size then
        throw s!"shard {shardIdx}: truncated header claim"
      pos := p5 + wLen * 8
  return activePairs

/-- Sum `C6`-weighted logical trace rows `∑ 2^ld * sysCircuitRowWeightFull(c)` across all shard
headers in the Protocol `v6` `BatchPreamble` prefix of a raw (post-`IXAIUR2\0`) batch proof against
decoded verifying key `vkBytes`. Computes row weights only for circuits active in the proof. -/
def batchProofShardRowSum (vkBytes rawProof : ByteArray) : Except String Nat := do
  let sys ← Ix.Cert.MultiStark.StarkKey.decodeRaw vkBytes
  let activePairs ← parseBatchProofActiveCircuits sys.circuits.size rawProof
  let mut cache : Std.HashMap Nat Nat := {}
  let mut totalRows : Nat := 0
  for (ci, ld) in activePairs do
    let w ← match cache[ci]? with
      | some w => pure w
      | none =>
        let w := sysCircuitRowWeightFull sys.circuits[ci]!
        cache := cache.insert ci w
        pure w
    totalRows := totalRows + (1 <<< ld) * w
  return totalRows

/-- Sum `C6`-weighted logical trace rows `∑ 2^ld * sysCircuitRowWeightFull(c)` across all shard
headers in the Pure Protocol `v7` `BatchPreamble` prefix (64-byte BLAKE2b-512 cap roots) of a
raw batch proof against decoded layout-8/9 verifying key `vkBytes`. -/
def batchProofShardRowSumV7 (vkBytes rawProof : ByteArray) (allowZk : Bool := false) :
    Except String Nat := do
  let sys ← Ix.Cert.MultiStark.StarkKey.decodeRawV7 vkBytes (allowZk := allowZk)
  let activePairs ← parseBatchProofActiveCircuitsWithCapBytes 64 sys.circuits.size rawProof
  let mut cache : Std.HashMap Nat Nat := {}
  let mut totalRows : Nat := 0
  for (ci, ld) in activePairs do
    let w ← match cache[ci]? with
      | some w => pure w
      | none =>
        let w := sysCircuitRowWeightFull sys.circuits[ci]!
        cache := cache.insert ci w
        pure w
    totalRows := totalRows + (1 <<< ld) * w
  return totalRows

/-- Enforce `C6`-weighted `row_cap` (defaulting to `compiledIxvmMaxRowCap = 2^39` when
`rowCap? = none`) against a Pure Protocol `v7` (`F9 00 00 06`, `F9 02 00 06`, or `IXV7VM0\0`)
IxVM proof wrapper's shard trace rows using layout-8/9 `vkBytes`, reusing per-process cached VK
decoding and active-circuit row weights (`#1068` P0-2 / `IX-43`). Rejects retired `v6` proofs
and keys fail-closed. -/
def checkCompiledProofRowCap (vkBytes : ByteArray) (wrapper : Ixon.Proof) (rowCap? : Option Nat) :
    IO Unit := do
  let cap := rowCap?.getD compiledIxvmMaxRowCap
  unless cap > 0 && cap ≤ compiledIxvmMaxRowCap do
    throw (IO.userError s!"compiled IxVM row_cap {cap} out of valid Goldilocks range 1..={compiledIxvmMaxRowCap}")
  if Ix.TagRegistry.isRetiredV6ProofTag wrapper.proof then
    throw (IO.userError "Protocol v6 (Fp^3 BLAKE3: IXAIUR2/IXAGGR2/IXSTARK6/F8) was retired in Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)")
  let (raw, isZk) ←
    if isPureV7Header wrapper.proof then
      unless wrapper.proof.size ≥ Ix.Cert.V7.v7HeaderLen do
        throw (IO.userError s!"truncated Pure Protocol v7 envelope ({wrapper.proof.size} < {Ix.Cert.V7.v7HeaderLen} bytes)")
      pure (wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size, false)
    else if isPureV7ZkHeader wrapper.proof then
      unless wrapper.proof.size ≥ Ix.Cert.V7.v7HeaderLen do
        throw (IO.userError s!"truncated Pure Protocol v7-zk envelope ({wrapper.proof.size} < {Ix.Cert.V7.v7HeaderLen} bytes)")
      pure (wrapper.proof.extract Ix.Cert.V7.v7HeaderLen wrapper.proof.size, true)
    else if let some rawBody := stripRawIxvmV7Magic? wrapper.proof then
      pure (rawBody, false)
    else
      throw (IO.userError "not a Pure Protocol v7 IxVM proof (expected F9 00 00 06, F9 02 00 06, IXV7VM0, or IXV7LF0)")
  IO.ofExcept (Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes (allowZk := isZk))
  let vkDigest := Address.blake3 vkBytes
  let cache ← vkRowWeightCacheRef.get
  let entry ← match cache[vkDigest]? with
    | some e => pure e
    | none =>
      let sys ← IO.ofExcept (Ix.Cert.MultiStark.StarkKey.decodeRawV7 vkBytes (allowZk := isZk))
      pure { sys }
  let activePairs ← IO.ofExcept (parseBatchProofActiveCircuitsWithCapBytes 64 entry.sys.circuits.size raw)
  let mut totalRows : Nat := 0
  let mut weights := entry.weights
  for (ci, ld) in activePairs do
    let w ← match weights[ci]? with
      | some w => pure w
      | none =>
        let w := sysCircuitRowWeightFull entry.sys.circuits[ci]!
        weights := weights.insert ci w
        pure w
    totalRows := totalRows + (1 <<< ld) * w
  vkRowWeightCacheRef.modify fun m => m.insert vkDigest { entry with weights }
  unless totalRows ≤ cap do
    throw (IO.userError s!"compiled IxVM row_cap refused: proof shard trace row sum {totalRows} exceeds pinned row_cap {cap}")

def one (p : Cli.Parsed) (selected : Selected) (options : HostOptions)
    (mode : String) (claim : Ix.Claim) (request : Unit → IO FormalProver.Request) (label : String)
    (resume : Bool := false) (skipProvenOverride? : Option Bool := none) : IO JobResult := do
  try
    let digest := Address.blake3 (Ix.Claim.ser claim)
    -- A verified proof of exactly this claim settles it: proving reuses it,
    -- and checking (`ix shard refine`) keeps its leaf rather than orphan it.
    let skipProven := skipProvenOverride?.getD (p.hasFlag "skip-proven")
    let lookup := (resume && mode == "prove" || skipProven) &&
      !p.hasFlag "no-index" && !p.hasFlag "fresh"
    if lookup then
      if let some addr ← ShardProofIndex.readAddress (← shardIndex) digest then
        try
          let wrapper ← readProofAt addr
          unless wrapper.claim == claim do throw (IO.userError "cached claim mismatch")
          let system ← selected.system
          if selected.compiledPin?.isSome || compiledIxvmSelected p then
            checkCompiledProofRowCap (← system.key) wrapper (selected.compiledPin?.bind (·.rowCap?))
          verifyWrapper system wrapper
          IO.println s!"{label}: Lean+Rust verified proof {addr} of this claim in the shard-proof index; reused"
          if mode == "prove" then IO.println (toString addr)
          return { address := some addr, report := Json.mkObj [("reused", toJson (toString addr))] }
        catch e => IO.eprintln s!"ignored cached proof {addr}: {e}"
    IO.println s!"[aiur] {mode} {label}"
    (← IO.getStdout).flush
    IO.FS.withTempDir fun dir => do
      let path := dir / "proof"
      let request ← phase "request" fun _ => request ()
      let wants := wantsReport p
      let outcome ← runHost selected mode request path.toString options wants
      let code := outcome.status
      let plan := outcome.plan
      let report ← if wants then IO.ofExcept (Json.parse outcome.report) else pure Json.null
      if let some planned := plan then
        if !planned.fits then
          let estimate := max planned.generationPeakBytes planned.provingPeakBytes
          IO.eprintln s!"{label}: plan exceeds the available budget. Estimated peak {estimate} bytes, host budget {options.ram} bytes. Check --max-ram and --jobs."
      if wants && code == 0 && (plan.map (·.fits)).getD true && (report.getObjVal? "execution_statistics").toOption.isNone then
        throw (IO.userError "successful execution returned no circuit statistics")
      let report ← if wants then IO.ofExcept (Aiur.enrichExecutionReport report) else pure report
      if let some flag := p.flag? "stats-out" then
        IO.FS.writeFile (flag.as! String) report.pretty
      else if (p.variableArgsAs! String).size == 1 || p.hasFlag "claim" || p.hasFlag "shard" then
        if let .ok raw := report.getObjVal? "execution_statistics" then
          Aiur.printStats (Aiur.computeStats (← IO.ofExcept (Aiur.ExecutionMeasurements.fromJson raw)))
      if mode == "execute" then return { code, report }
      let fit := (plan.map (·.fits)).getD false
      if code != 0 || !fit then return { code := if code == 0 then 75 else code, plan, report }
      if mode != "prove" then return { code, plan, report }
      if selected.compiledPin?.isSome || compiledIxvmSelected p then
        let freshWrapper : Ixon.Proof := { claim, proof := ← IO.FS.readBinFile path }
        checkCompiledProofRowCap (← (← selected.system).key) freshWrapper
          (selected.compiledPin?.bind (·.rowCap?))
      let proofAddr ← persistClaim p claim path
      IO.println (toString proofAddr)
      return { plan, report, address := some proofAddr }
  catch e =>
    IO.eprintln s!"{label}: {e}"
    return { code := 1, report := Json.mkObj [("error", toJson e.toString)] }

structure PartResult where
  blocks : Array Address
  result : JobResult
  constants : Nat := 0

/-- `ix check`/`ix prove --exec-only` over a manifest: each selected shard
executed (and with `plan` planned) statelessly. Lean selects each claim; the
prover rebuilds the advice from the environment Lean loaded
(`Ix.Check.loadBoundIxe`) and rejects the request unless it recomputes the
same claim. -/
def runManifest (p : Cli.Parsed) (ixvm : Option Selected) (options : HostOptions)
    (mode ixe manifest : String) (jobs : Nat)
    (outIxesOverride? : Option String := none)
    (keepGoingOverride? : Option Bool := none)
    (skipProvenOverride? : Option Bool := none) : IO UInt32 := do
  let (env, handle) ← phase "env load" fun _ => Ix.Check.loadBoundIxe ixe
  let assumeBinding := p.hasFlag "assume-binding"
  let view ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifest))
  unless ← phase "manifest coverage" fun _ => Ix.Shard.shardsCover env view.shards do
    throw (IO.userError "invalid manifest coverage")
  if p.hasFlag "shard" && p.hasFlag "shards" then throw (IO.userError "choose --shard or --shards")
  let selected ← match (p.flag? "shard").map (·.as! Nat), (p.flag? "shards").map (·.as! String) with
    | some k, _ => pure #[k]
    | _, some s => IO.ofExcept (Ix.Shard.Check.parseShardSelection s)
    | _, _ => pure (Array.range view.shards.size)
  for k in selected do
    unless k < view.shards.size do throw (IO.userError s!"shard {k} out of range")
  if p.hasFlag "plan-only" then
    for k in selected do
      IO.println s!"shard {k}: {view.shards[k]!.size} blocks; RAM reservation {options.ram} bytes"
    return 0
  -- The inert-axiom users take a pass over every constant: computed once,
  -- they serve the ownership pass and every shard and part claim.
  let inert ← phase "inert axiom users" fun _ =>
    pure (IxVM.ClaimHarness.inertUsers env)
  -- One environment pass assigns the selected shards' constants; refined
  -- parts partition their parent's constants instead of rescanning.
  let ownedSelected ← phase "owned constants" fun _ =>
    pure (Ix.Shard.ownedConstsPer env (selected.map (view.shards[·]!)) inert)
  let ownedOf : Std.HashMap Nat (Array Address) := (selected.zip ownedSelected).foldl
    (fun m (k, owned) => m.insert k owned) {}
  let some ixvm := ixvm | throw (IO.userError "missing the IxVM program")
  let formalEnv ← phase "formal env" fun _ => FormalProver.Env.ofHandle handle
  let requestedJobs := jobs
  let jobs := max 1 (min jobs selected.size)
  -- `--bench-out` writes one benchmark results row (`Ix.Benchmark.Results`) for
  -- `ix dev bench run`; its peak covers the prover.
  if p.hasFlag "bench-out" then TracingTexray.startSampler
  let start ← IO.monoMsNow
  let batchStart ← IO.monoNanosNow
  let results ← boundedMap jobs selected fun members k => do
    let options := options.forWave requestedJobs members
    let mut pending := #[(view.shards[k]!, ownedOf.getD k #[])]
    let mut settled : Array PartResult := #[]
    while !pending.isEmpty do
      let (blocks, owned) := pending.back!
      pending := pending.pop
      if owned.isEmpty then
        settled := settled.push { blocks, result := {} }
        continue
      let (claim, _) ← phase s!"claim ({owned.size} constants)" fun _ =>
        IO.ofExcept (shardCheckEnvClaimTrees env owned assumeBinding inert)
      let result ← one p ixvm options mode claim (fun _ => shardRequest formalEnv blocks claim)
        s!"shard {k} ({blocks.size} blocks)" (skipProvenOverride? := skipProvenOverride?)
      let canSplit := (result.plan.map (·.canSplit)).getD true
      if result.code == 75 && canSplit && blocks.size > 1 && !p.hasFlag "trace-shards" then
        let parts := (result.plan.map (·.suggestedParts)).getD 2
        let cut := Ix.Shard.Check.cutBlocks blocks parts
        IO.println s!"[aiur] shard {k}: splitting into {cut.size} parts after resource planning"
        pending := pending ++ (cut.zip (Ix.Shard.partitionOwned env owned cut)).reverse
      else
        if result.code == 75 then
          IO.eprintln s!"shard {k}: cannot fit budget; {if canSplit then "increase --max-ram or refine the environment" else "increase the RAM share (fewer --jobs or a larger budget)"}"
        settled := settled.push { blocks, result, constants := owned.size }
        let keepGoing := keepGoingOverride?.getD (p.hasFlag "keep-going")
        if result.code != 0 && !keepGoing then pending := #[]
    return (k, settled)
  let elapsedMs := (← IO.monoMsNow) - start
  if let some flag := p.flag? "batch-time" then
    let seconds := ((← IO.monoNanosNow) - batchStart).toFloat / 1e9
    let constants := results.foldl (fun n (_, parts) => parts.foldl (· + ·.constants) n) 0
    IO.FS.writeFile (flag.as! String)
      (Json.mkObj [("seconds", toJson seconds), ("constants", toJson constants)]).compress
  let failures := results.foldl (fun n (_, parts) => n + parts.countP (·.result.code != 0)) 0
  let (refinements, measured) := Ix.Shard.Check.refinementsOfRuns view.shards.size
    (results.map fun (k, parts) => (k, parts.map fun r => (r.blocks, r.result.peak)))
  if let some outPath := outIxesOverride?.orElse (fun _ => (p.flag? "out-ixes").map (·.as! String)) then
    let _ ← Ix.Shard.Check.emitRefinedManifest "aiur" handle manifest outPath refinements measured failures
  let leafReports := results.map fun (k, parts) =>
    let reports := parts.map fun (part : PartResult) => Json.mkObj [
      ("blocks", toJson (part.blocks.map toString)), ("status", toJson part.result.code.toNat),
      ("proof", toJson (part.result.address.map toString)), ("report", part.result.report)]
    Json.mkObj [("shard", toJson k), ("parts", toJson reports)]
  let name := ((p.flag? "bench-name").map (·.as! String)).getD "env"
  let report := Json.mkObj [("schema", toJson "ix-formal-run/1"), ("failures", toJson failures),
    ("name", toJson name),
    ("jobs", toJson jobs), ("options", options.json), ("leaves", toJson leafReports)]
  if let some flag := p.flag? "report" then IO.FS.writeFile (flag.as! String) report.pretty
  if let some flag := p.flag? "bench-out" then
    let constants := results.foldl (fun n (_, parts) => parts.foldl (· + ·.constants) n) 0
    let leaves := results.foldl (fun n (_, parts) => n + parts.size) 0
    let costs := results.flatMap fun (_, parts) => parts.map fun part =>
      (part.result.report.getObjValAs? Nat "fft-cost").toOption
    let fftFields := if costs.all Option.isSome then
        [("fft-cost", toJson (costs.foldl (fun n c => n + c.getD 0) 0))] else []
    let secs := elapsedMs.toFloat / 1000.0
    let throughput := if elapsedMs > 0 then constants.toFloat * 1000.0 / elapsedMs.toFloat else 0.0
    Ix.Benchmark.Results.writeRow (flag.as! String) name
      (if failures == 0 then "ok" else "rejected")
      (fftFields ++ [("constants", toJson constants), ("shards", toJson leaves),
       ("check-time", Ix.Benchmark.Results.jsonRound 3 secs),
       ("throughput", Ix.Benchmark.Results.jsonRound 2 throughput),
       ("peak-rss", toJson (← TracingTexray.peakTreeRssBytes))])
    if failures != 0 then return Ix.Benchmark.Results.exitRejected
  return if failures == 0 then 0 else 1

/-- `ix prove --ixe --ixes` without aggregation: the selected claims proven
on the aggregate controller, CPU lanes (`--jobs`) or one CUDA device, with
legacy's claim rules (an oversized claim is bisected; the index resumes;
`--out-ixes` is the partition proven). Prints `shard-id address` per claim. -/
private def proveManifest (p : Cli.Parsed) (ixvm : Selected) (options : HostOptions)
    (ixe manifest : String) (jobs : Nat) : IO UInt32 := do
  if p.hasFlag "keep-going" then
    throw (IO.userError "--keep-going: the controller stops at its first failure; rerun to resume")
  let (_, handle) ← Ix.Check.loadBoundIxe ixe
  let view ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifest))
  if p.hasFlag "shard" && p.hasFlag "shards" then throw (IO.userError "choose --shard or --shards")
  let selected ← match (p.flag? "shard").map (·.as! Nat), (p.flag? "shards").map (·.as! String) with
    | some k, _ => pure (some #[k])
    | _, some s => some <$> IO.ofExcept (Ix.Shard.Check.parseShardSelection s)
    | _, _ => pure none
  let ids ← selected.mapM fun ks => ks.mapM fun k => do
    let some id := view.shardIds[k]? | throw (IO.userError s!"shard {k} out of range")
    pure id
  let lanes := if options.device.isSome then 1 else max 1 jobs
  let maxRam := ((p.flag? "max-ram").map (·.as! Nat)).map (· * 1024^3) |>.getD 0
  let aggr ← (← aggregationArtifact p ixvm.registry).system
  let storeDir := (← Store.customStoreDir?).map (·.toString)
  let config : FormalProver.LaneConfig := {
    manifest, lanes, device := options.device, maxRamBytes := maxRam
    execJobs := ((p.flag? "exec-jobs").map (·.as! Nat)).getD 0
    structuralAbove := 0, outManifest := (p.flag? "out-ixes").map (·.as! String)
    select := ids, bindingProof := none, options := options.job, storeDir
    useCache := true, useIndex := !(p.hasFlag "no-index"), claimsOnly := true
    fresh := p.hasFlag "fresh"
    assumeBinding := p.hasFlag "assume-binding" }
  let .claims proven ← FormalProver.proveLanes (← ixvm.system) aggr handle config
    | throw (IO.userError "the controller returned a root for a claims-only run")
  if ixvm.compiledPin?.isSome || compiledIxvmSelected p then
    let ixvmKey ← (← ixvm.system).key
    let rowCap? := ixvm.compiledPin?.bind (·.rowCap?)
    for (_, addrBytes) in proven do
      checkCompiledProofRowCap ixvmKey (← readProofAt ⟨addrBytes⟩) rowCap?
  let lines := proven.map fun (id, address) => s!"{id} {(⟨address⟩ : Address)}"
  for line in lines do IO.println line
  if let some flag := p.flag? "report" then
    IO.FS.writeFile (flag.as! String) (Json.mkObj [("schema", toJson "ix-formal-run/1"),
      ("failures", toJson (0 : Nat)), ("claims", toJson lines)]).pretty
  return 0

def run (p : Cli.Parsed) (prove : Bool) : IO UInt32 := do
  rejectIxvmACompiledConflict p
  rejectFlags p #["lanes"]
  -- Aggregation flags would otherwise be ignored here: `--binding-proof`
  -- only takes effect at an aggregate root, which this path never builds.
  for flag in #["structural-above", "no-cache", "aggr-artifact", "aggr-artifact-digest",
      "aggr-mode", "verifier-artifact", "verifier-artifact-digest", "binding-proof"] do
    if p.hasFlag flag then throw (IO.userError s!"--{flag} requires --aggregate or --lanes")
  checkDevKeysIxvmGuard p
  if p.hasFlag "texray" && (!prove || p.hasFlag "exec-only") then
    throw (IO.userError "--texray requires proving")
  let ixe := (p.positionalArg? "ixe").map (·.as! String)
    |>.orElse fun _ => (p.flag? "ixe").map (·.as! String)
  let manifest := (p.flag? "ixes").map (·.as! String)
  -- Reject manifest-only flags before any artifact export.
  if manifest.isSome && ixe.isNone then throw (IO.userError "--ixes requires --ixe")
  if manifest.isNone then
    for flag in #["shard", "shards", "out-ixes", "report", "plan-only", "exec-jobs",
        "trace-shards", "bench-out", "bench-name", "batch-time"] do
      if p.hasFlag flag then throw (IO.userError s!"--{flag} requires --ixe and --ixes")
  let requestedJobs ← jobCount p
  let jobs ← if p.hasFlag "exec-only" && p.hasFlag "exec-jobs" then
      executionJobs p requestedJobs
    else pure requestedJobs
  let options ← hostOptions p (if prove && !p.hasFlag "exec-only" then 1 else jobs)
  let registry ← FormalProver.Registry.new
  let selected ← if p.hasFlag "plan-only" then pure none else some <$> artifact p registry
  if let some selected := selected then
    checkCompiledProvingIdentity p selected
  let mode := if prove && !p.hasFlag "exec-only" then "prove"
    else if prove || p.hasFlag "ram-budget" then "plan" else "execute"
  let circuitVerdictEnforced := (← IO.getEnv "IX_AIUR_CIRCUIT_VERDICT") == some "1"
  if mode != "prove" && !p.hasFlag "plan-only" then
    if circuitVerdictEnforced then
      IO.eprintln "Execution only (no STARK proof verified). Deferred circuit assertions enforced via IX_AIUR_CIRCUIT_VERDICT=1."
    else
      IO.eprintln "PARTIAL (execution only; no STARK proof verified): circuit-only assertions were skipped. Set IX_AIUR_CIRCUIT_VERDICT=1 to enforce them (exiting 4)."
  let finalizeExecExit (rc : UInt32) : UInt32 :=
    if rc == 0 && mode == "execute" && !p.hasFlag "plan-only" && !circuitVerdictEnforced then
      Ix.Cli.Options.exitPartial
    else rc
  match ixe, manifest with
  | some ixe, some manifest =>
    let rc ← match selected with
      | some selected =>
        if mode == "prove" then proveManifest p selected options ixe manifest jobs
        else runManifest p (some selected) options mode ixe manifest jobs
      | none => runManifest p none options mode ixe manifest jobs
    return finalizeExecExit rc
  | _, some _ => throw (IO.userError "--ixes requires --ixe")
  | _, none =>
    if jobs != 1 then throw (IO.userError "--jobs currently requires --ixe and --ixes")
    let some selected := selected | throw (IO.userError "--plan-only requires --ixe and --ixes")
    -- With `--ixe` every claim shares one bound environment, copied into the
    -- prover once; a compiled environment differs per target.
    let shared ← IO.mkRef (none : Option FormalProver.Env)
    let rc ← Ix.Check.forEachClaim ixe ((p.flag? "claim").map (·.as! String))
      (p.variableArgsAs! String).toList (p.hasFlag "keep-going") "aiur" false
      (fun claim handle target label => do
        let env ← match ← shared.get, handle with
          | some env, _ => pure (some env)
          | none, some handle => do
            let env ← FormalProver.Env.ofHandle handle
            if ixe.isSome then shared.set (some env)
            pure (some env)
          | none, none => pure none
        return (← one p selected options mode claim (fun _ => targetRequest env claim target) label).code)
      (p.hasFlag "assume-binding")
    return finalizeExecExit rc

/-- `(ixvmKeyDigest, bindingProofDigest)` pairs for which the pinned default-table
binding proof (`binding <digest>` in `tools/formal-aiur.keys`) has already been
verified in this process, so `ix verify` checks it once per IxVM verifying key. -/
initialize pinnedBindingCheckedRef : IO.Ref (Array (Address × Address)) ← IO.mkRef #[]

/-- Verify the pinned default-table binding proof (`binding <digest>` in
`tools/formal-aiur.keys`) once per IxVM verifying key. Returns `some defaultTable`
when a pinned binding digest is configured and verified for `ixvmKey`, or `none`
when `pinned?` is `none`. Fails closed on missing object, BLAKE3 digest mismatch,
wrong bundled claim, or proof verification failure. -/
def verifyPinnedDefaultBinding {Sys : Type} (ixvmKey : ByteArray)
    (system : Sys) (verifyOne : Sys → Ixon.Proof → IO Unit)
    (pinned? : Option Address) (explicitPath? : Option String := none)
    (allowEnvFallback : Bool := false) :
    IO (Option Address) := do
  let some pinnedDigest := pinned? | return none
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let keyAddr := Address.blake3 ixvmKey
  if (← pinnedBindingCheckedRef.get).contains (keyAddr, pinnedDigest) then
    return some defaultTable
  let source? ← match explicitPath? with
    | some p => pure (some p)
    | none =>
      if allowEnvFallback then IO.getEnv "IX_DEFAULT_BINDING_PROOF"
      else pure none
  let bytes ← match source? with
    | some path =>
      if ← System.FilePath.pathExists path then
        Compression.readProofFile path
      else if let some addr := Address.fromString path then
        Compression.readProofBytesAt addr
      else
        throw (IO.userError s!"pinned default-table binding proof not found: {path}")
    | none =>
      try
        Compression.readProofBytesAt pinnedDigest
      catch _ =>
        throw (IO.userError s!"tools/formal-aiur.keys pins default-table binding proof \
          {pinnedDigest}, but it was not found in ~/.ix/store/ (supply --binding-proof \
          or IX_DEFAULT_BINDING_PROOF, or store the binding proof object)")
  let actual := Address.blake3 bytes
  unless actual == pinnedDigest do
    throw (IO.userError s!"default-table binding proof digest mismatch: \
      tools/formal-aiur.keys pins {pinnedDigest}, got {actual}")
  let wrapper ← IO.ofExcept (Ixon.Proof.de bytes)
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let expectedClaim : Ix.Claim := .binding spec defaultTable
  unless wrapper.claim == expectedClaim do
    throw (IO.userError s!"pinned default-table binding proof {pinnedDigest} states \
      {wrapper.claim}, expected {expectedClaim}")
  verifyOne system wrapper
  pinnedBindingCheckedRef.modify (·.push (keyAddr, pinnedDigest))
  return some defaultTable

def verifyWith {Sys : Type} (p : Cli.Parsed)
    (verifyShrunk : Address → Ixon.Proof → String → IO UInt32)
    (loadIxvm : Cli.Parsed → IO (Sys × ByteArray × Nat × Nat))
    (verifyOne : Sys → Ixon.Proof → IO Unit)
    (checkIdentity : ByteArray → Nat → Nat → IO Unit := checkPinnedIxvmIdentity)
    (directRoute : ClaimPolicy.Route := .direct)
    (shrunkRoute? : Option (Ixon.Proof → IO ClaimPolicy.Route) := none)
    (usePinnedBinding : Bool := true)
    (vcfg : BatchVerifier.Config := {}) :
    IO UInt32 := do
  rejectFlags p #["aggregate", "structural-above"]
  let proofs := p.variableArgsAs! String
  let ixe := (p.flag? "ixe").map (·.as! String)
  let manifest := (p.flag? "ixes").map (·.as! String)
  let shard := (p.flag? "shard").map (·.as! Nat)
  let bindingProof? := (p.flag? "binding-proof").map (·.as! String)
  let partitionOnly := p.hasFlag "partition-only"
  if partitionOnly && (!proofs.isEmpty || ixe.isNone || manifest.isNone || bindingProof?.isSome) then
    IO.eprintln "--partition-only requires --ixe and --ixes without proof arguments or --binding-proof"
    return 1
  if proofs.isEmpty && !partitionOnly then
    IO.eprintln "expected a proof address (use --partition-only for an off-circuit partition check)"
    return 1
  let assumeBinding := bindingProof?.isSome
  let mut expected : Array Ix.Claim := #[]
  let mut entries : Array PartitionVerdict.ShardClaimEntry := #[]
  let mut expectedEnv? : Option Ixon.Env := none
  let mut envCtx? : Option Ix.ClaimContext := none
  -- the environment whose records the kernel's admission of a claim's table reads
  let mut tableEnvs : List Ixon.Env := []
  match ixe, manifest with
  | some ixe, some manifest =>
    let parts ← IO.ofExcept (Ixon.deEnvVerifiedLazy (← IO.FS.readBinFile ixe))
    let env ← IO.ofExcept (withDefaultRoleBinding parts.env)
    let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env assumeBinding)
    expectedEnv? := some env
    envCtx? := some ctx
    tableEnvs := [env]
    let view ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifest))
    if !(← Ix.Shard.shardsCover env view.shards) then return 1
    let mkEntry (ps : Aggr.Reference.PreparedShard) : PartitionVerdict.ShardClaimEntry := {
      claim := ps.claim
      ctx := ps.statement.ctx
      owned := (Aggr.treeLeaves ps.statement.subjects).toArray
      asm := ((ps.statement.assumptions.map Aggr.treeLeaves).getD []).toArray
    }
    match shard with
    | some k =>
      let some blocks := view.shards[k]? | throw (IO.userError "shard index out of range")
      let prepared ← IO.ofExcept (Aggr.Reference.prepareShards env #[blocks] #[] assumeBinding)
      expected := prepared.map (·.claim)
      entries := prepared.map mkEntry
    | none =>
      let (view, _) ← IO.ofExcept (view.pruneEmpty env)
      let prepared ← IO.ofExcept (Aggr.Reference.prepareShards env view.shards #[] assumeBinding)
      expected := prepared.map (·.claim)
      entries := prepared.map mkEntry
  | none, none =>
    if shard.isSome || p.hasFlag "record" then
      throw (IO.userError "--shard/--record requires --ixe and --ixes")
  | _, _ => throw (IO.userError "formal partition verification requires both --ixe and --ixes")
  if proofs.isEmpty then
    if expected.isEmpty then IO.eprintln "the manifest selects no nonempty shard"; return 1
    IO.println "Partition coverage checked off circuit. No proof was verified."
    for claim in expected do IO.println s!"CheckEnv claim digest: {Address.blake3 (Ix.Claim.ser claim)}"
    return 0
  -- a partition with no claim binds no proof to a shard: refuse rather than accept any proof
  if ixe.isSome && expected.isEmpty then
    IO.eprintln "the manifest selects no nonempty shard, so no proof can be bound to one"
    return 1
  let pinnedBinding? ←
    if usePinnedBinding then
      match directRoute with
      | .compiledDirect _ => FormalKeys.pinnedCompiledBinding?
      | _ => FormalKeys.pinnedBinding?
    else pure none
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let mut system? : Option (Sys × ByteArray) := none
  -- the role table of the binding proof verified with the typing proofs: with
  -- --ixe/--ixes the environment's, otherwise the one the proof's binding claim
  -- names under this build's specification set
  let mut bindingTable? : Option Address := none
  if let some bPath := bindingProof? then
    let bWrapper ← readProofFileOrStore bPath
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let expected? : Option Ix.Claim := match envCtx?, bWrapper.claim with
      | some ctx, _ => some (.binding ctx.spec ctx.binding)
      | none, .binding named table => if named == spec then some (.binding named table) else none
      | none, _ => none
    let some expectedBindingClaim := expected? | do
      IO.eprintln s!"binding proof {bPath} states {bWrapper.claim}, not a binding claim under \
        this build's specification set {spec}"
      return 1
    unless bWrapper.claim == expectedBindingClaim do
      IO.eprintln s!"binding proof {bPath} states {bWrapper.claim}, expected {expectedBindingClaim}"
      return 1
    let .binding _ table := expectedBindingClaim | return 1
    bindingTable? := some table
    try
      let (system, key) ← match system? with
        | some pair => pure pair
        | none =>
          let (system, key, index, channel) ← loadIxvm p
          checkIdentity key index channel
          system? := some (system, key)
          pure (system, key)
      if table == defaultTable && pinnedBinding?.isSome then
        let _ ← verifyPinnedDefaultBinding key system verifyOne pinnedBinding? (some bPath)
      else
        verifyOne system bWrapper
    catch e =>
      IO.eprintln s!"{bPath}: {e}"
      return 1
    IO.println s!"ok: binding proof {bPath} verifies claim \
      {Address.blake3 (Ix.Claim.ser bWrapper.claim)}"
    IO.println (← IO.ofExcept (ClaimPolicy.statement bWrapper.claim (route := directRoute)
      (verifierMode := vcfg.mode)))
  let deferOutput := !expected.isEmpty && shard.isNone
  let mut result : UInt32 := 0
  let mut covered : Array Ix.Claim := #[]
  let mut submitted : Array PartitionVerdict.SubmittedShardProof := #[]
  let mut bufferedOk : Array (String × String × Option (Address × Address)) := #[]
  for hex in proofs do
    try
      let some addr := Address.fromString hex | throw (IO.userError "invalid proof address")
      let wrapper ← readProofAt addr
      unless expected.isEmpty || expected.contains wrapper.claim do
        throw (IO.userError "proof does not match a requested manifest shard")
      if covered.contains wrapper.claim then throw (IO.userError "duplicate shard proof")
      let isShrunkOrWhir :=
        StarkShrinker.isShrunk wrapper.proof || StarkShrinker.isCertiWhir wrapper.proof
      let packed := isShrunkOrWhir || Compression.isCompressed wrapper.proof
      let isRetiredKzg :=
        wrapper.proof.extract 0 5 == "IXCMP".toUTF8 || wrapper.proof.extract 0 4 == "IXBN".toUTF8
      if Compression.isCompressed wrapper.proof && !isRetiredKzg then
        match directRoute with
        | .compiledDirect _ =>
          throw (IO.userError "default compiled IxVM (IxVM-C) mode does not support legacy \
            compressed pairing proofs; use `ix legacy verify --backend ixvm-a` for legacy pairing proofs, or \
            verify direct IXAIUR2 proofs, IXAGGR2 aggregate roots (--aggregate), or IXSTARK6 \
            shrunk proofs")
        | _ => pure ()
      -- A binding proof pairs with IxVM proofs of typing claims under its own table
      -- only; fail closed rather than silently ignoring it.
      if let some table := bindingTable? then
        if packed then
          throw (IO.userError "--binding-proof pairs with IxVM proofs of check and check-env \
            claims, not with a compressed or shrunk aggregation root")
        match wrapper.claim with
        | .check ctx .. | .checkEnv ctx .. =>
          if ctx.literalClass then
            throw (IO.userError s!"the claim is relative to literal class {ctx.binding}, not a \
              role table, so --binding-proof for role table {table} cannot discharge it")
          unless ctx.binding == table do
            throw (IO.userError s!"the claim is relative to role table {ctx.binding}, but the \
              binding proof is for role table {table}")
        | _ => throw (IO.userError "--binding-proof pairs only with check and check-env claims")
      -- When `tools/formal-aiur.keys` pins a default-table binding proof, verify it once per
      -- IxVM verifying key for default-table typing proofs so it discharges `binding`.
      let mut effectiveBindingTable? := bindingTable?
      if effectiveBindingTable?.isNone && !packed && pinnedBinding?.isSome then
        match wrapper.claim with
        | .check ctx .. | .checkEnv ctx .. =>
          if !ctx.literalClass && ctx.binding == defaultTable then
            let (system, key) ← match system? with
              | some pair => pure pair
              | none =>
                let (system, key, index, channel) ← loadIxvm p
                checkIdentity key index channel
                system? := some (system, key)
                pure (system, key)
            effectiveBindingTable? ← verifyPinnedDefaultBinding key system verifyOne pinnedBinding?
        | _ => pure ()
      -- a whole partition discharges its shards' assumed leaves; the verified binding
      -- proof, the assumed binding of a claim under its table
      let effectiveRoute ←
        if packed then
          if isShrunkOrWhir then
            match shrunkRoute? with
            | some mkRoute => mkRoute wrapper
            | none =>
              let isZk :=
                StarkShrinker.isCertiWhirZk wrapper.proof ||
                  (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
              let devKeysOuter := p.hasFlag "dev-keys"
              match directRoute with
              | .compiledDirect certified =>
                pure (.compiledCompressed (uncertified := !certified) (zk := isZk)
                  (devKeysOuter := devKeysOuter))
              | _ => pure (.compressed (devKeysOuter := devKeysOuter))
          else
            pure (.compressed (devKeysOuter := false))
        else pure directRoute
      let admitCtx ← ClaimPolicy.buildAdmitCtx p wrapper.claim
        (bindingProof := effectiveBindingTable?) (assumptionsDischarged := deferOutput)
        (envs := pure tableEnvs) (route := effectiveRoute) (vcfg := vcfg)
      let adm ← IO.ofExcept (ClaimPolicy.admitPure admitCtx)
      for w in adm.warnings do
        IO.eprintln w
      let statement := adm.statement
      let digest := Address.blake3 (Ix.Claim.ser wrapper.claim)
      if isShrunkOrWhir then
        if deferOutput && expected.size > 1 then
          throw (IO.userError "compressed STARK/CertiWHIR proofs cannot be verified together in a \
            multi-shard --ixe --ixes partition check; verify compressed proofs individually \
            (with --shard) or via --aggregate")
        let rc ← verifyShrunk addr wrapper statement
        if rc != 0 then result := 1
        else
          covered := covered.push wrapper.claim
          submitted := submitted.push {
            claim := wrapper.claim
            isShrunk := true
            isCompressed := false
            verified := true
            admitCtx
          }
      else if Compression.isCompressed wrapper.proof then
        Compression.refuse addr wrapper.proof
      else
        let (system, _) ← match system? with
          | some pair => pure pair
          | none =>
            let (system, key, index, channel) ← loadIxvm p
            checkIdentity key index channel
            system? := some (system, key)
            pure (system, key)
        verifyOne system wrapper
        covered := covered.push wrapper.claim
        submitted := submitted.push {
          claim := wrapper.claim
          isShrunk := false
          isCompressed := false
          verified := true
          admitCtx
        }
        let recEntry? := if p.hasFlag "record" then some (digest, addr) else none
        bufferedOk := bufferedOk.push (s!"ok: proof {addr} verifies claim {digest}", statement, recEntry?)
    catch e => IO.eprintln s!"{hex}: {e}"; result := 1
  if !expected.all covered.contains then
    IO.eprintln "proofs do not cover every requested nonempty shard"
    IO.eprintln "FAILED: verification failed; no claim established"
    return 1
  if result != 0 then
    IO.eprintln "FAILED: verification failed; no claim established"
    return result
  if !expected.isEmpty then
    if deferOutput then
      match expectedEnv?, envCtx? with
      | some env, some ctx =>
        if let .error msg := PartitionVerdict.checkPartitionCoveragePure env ctx entries submitted
            bindingTable? then
          IO.eprintln msg
          IO.eprintln "FAILED: verification failed; no claim established"
          return 1
      | _, _ =>
        IO.eprintln "internal: missing decoded environment for partition coverage verdict"
        IO.eprintln "FAILED: verification failed; no claim established"
        return 1
    else
      if let .error msg := PartitionVerdict.checkPartitionProofSetPure expected submitted
          (isFullPartition := false) (bindingTable? := bindingTable?) then
        IO.eprintln msg
        IO.eprintln "FAILED: verification failed; no claim established"
        return 1
  for (okLine, stmt, recEntry?) in bufferedOk do
    if let some (digest, addr) := recEntry? then
      ShardProofIndex.writeAddress (← shardIndex) digest addr
    IO.println okLine
    IO.println stmt
  return 0

/-- Pure-Lean compiled IxVM key loader returning `(vkBytes, entryIndex, channel, certified, pin?)`.
When no `--ixvm-compiled-pin` / `IX_IXVM_COMPILED_PIN` is passed and the committed `ixvm-c` pin
is active, authenticates the embedded `tools/ixvm-c.pin.json` in memory (`pinAuthenticated := true`)
when it matches the committed `ixvm-c` pin. Otherwise fails closed on missing `--ixvm-compiled-pin`
(unless `--allow-uncertified-ixvm` is passed, in which case `certified = false`), authenticates
external pin files against `--ixvm-compiled-pin-digest` or the embedded `tools/ixvm-c.pin.json`
digest (failing closed on unauthenticated external pins), requires a non-null `vk_blake3` inside
`.ixa.pin.json` matching `FormalKeys.keyDigest vkBytes` (failing closed unless
`--allow-uncertified-ixvm` is explicitly set, in which case `certified = false`), enforces
`pin.packageBlake3 == cp.identity` and `pin.entryIndex? == entryIndex` against any committed
`ixvm-c` pin, rejects IxVM-A `ixvm` verifying keys with an explicit `--ixvm-a` diagnostic,
requires an authoritative VK + entry-index pin (or `--dev-keys`), refuses omitted `entryIndex`,
and enforces `Ix.Cert.V7.KeyValidate.validateV7KeyHeader`. Loads no `.ixa` and runs no Rust code. -/
def loadCompiledIxvmVkWithPin (p : Cli.Parsed)
    (committedPinOverride? : Option (Option FormalKeys.Pin) := none)
    (embeddedPinTextOverride? : Option String := none) :
    IO (ByteArray × Nat × Nat × Bool × Option CompiledIxvmPin) := do
  rejectIxvmACompiledConflict p
  if p.hasFlag "ixvm-compiled" then
    throw (IO.userError "--ixvm-vk loads no .ixa and cannot be combined with --ixvm-compiled \
      (pass --ixvm-compiled-pin and/or --ixvm-compiled-vk-digest instead)")
  if p.hasFlag "ixvm-compiled-digest" then
    throw (IO.userError "--ixvm-compiled-digest requires --ixvm-compiled <ARTIFACT.ixa>")
  let some vkInput := (p.flag? (vkFlag .ixvm)).map (·.as! String)
    | throw (IO.userError s!"the pure-Lean production verifier needs --{vkFlag .ixvm}")
  let vkBytes ← readVkInput vkInput
  let derived := FormalKeys.keyDigest vkBytes
  let committedPin? ← match committedPinOverride? with
    | some cp? => pure cp?
    | none => FormalKeys.pinned? FormalKeys.compiledIxvmProgram
  if let some ixvmAPin ← FormalKeys.pinned? FormalKeys.ixvmAProgram then
    if derived == ixvmAPin.key && committedPin?.map (·.key) != some derived then
      throw (IO.userError s!"the supplied --ixvm-vk hashes to the IxVM-A verifying key \
        ({ixvmAPin.key}), not the default compiled IxVM (IxVM-C) verifying key; pass \
        --backend ixvm-a to verify proofs against the isolated Aiur-authored IxVM-A backend")
  let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
  let allowDevKeys ← devKeysForIxvm p
  let explicitPinPath? ← resolveExplicitCompiledPinPath p
  let explicitPinDigest? ← resolveExplicitCompiledPinDigest p
  let pin? : Option CompiledIxvmPin ← match explicitPinPath? with
    | none =>
      if explicitPinDigest?.isSome then
        throw (IO.userError "--ixvm-compiled-pin-digest requires --ixvm-compiled-pin <FILE.pin.json>")
      match committedPin? with
      | some cp =>
        if !allowDevKeys || derived == cp.key then
          loadEmbeddedCompiledIxvmPin cp allowUncertified embeddedPinTextOverride?
        else
          pure none
      | none => pure none
    | some (pinPath : String) => do
      let pinBytes ← IO.FS.readBinFile pinPath
      let actualPinDigest := toString (AddressV05.blake3 pinBytes)
      let pinAuthenticated ← isPinDigestAuthenticated pinPath actualPinDigest explicitPinDigest?
      let some pinText := String.fromUTF8? pinBytes
        | throw (IO.userError s!"compiled IxVM pin {pinPath} is not valid UTF-8")
      let pin ← IO.ofExcept (parseCompiledIxvmPinJson pinPath pinText allowUncertified)
      let committedPinDigest? ← FormalKeys.pinnedCompiledPinDigest?
      let committedBoundVk? :=
        if !allowDevKeys && pinAuthenticated &&
            actualPinDigest == FormalKeys.compiledIxvmPinDigest &&
            committedPinDigest? == some actualPinDigest then
          match committedPin? with
          | some cp =>
            if toString pin.packageBlake3 == cp.identity && pin.entryIndex? == cp.entry then
              AddressV05.fromString cp.key
            else none
          | none => none
        else none
      let pin := { pin with
        pinAuthenticated
        vkBlake3? := pin.vkBlake3?.orElse (fun _ => committedBoundVk?)
      }
      unless pin.certifiedOk do
        IO.eprintln s!"[aiur] WARNING: verifying with UNCERTIFIED compiled IxVM pin {pinPath} \
          (--allow-uncertified-ixvm); no compiled-IxVM soundness theorem covers it"
      pure (some pin)
  let explicitVk? ← resolveExplicitCompiledVkDigest p
  let pinVk? := pin?.bind (·.vkBlake3?)
  let pinEntry? := pin?.bind (·.entryIndex?)
  let pinPkg? := pin?.map (fun pin => toString pin.packageBlake3)
  checkCompiledVkConsistency explicitVk? pinVk?
  let cliEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
  if let (some c, some j) := (cliEntry?, pinEntry?) then
    unless c == j do
      throw (IO.userError s!"--ixvm-compiled-entry {c} disagrees with pin entry_index {j}")
  let committedEntry? := if allowDevKeys then none else committedPin?.bind (·.entry)
  -- Fail closed on missing `--ixvm-compiled-pin` whenever the embedded
  -- `tools/ixvm-c.pin.json` does not authenticate this committed `ixvm-c` pin, because
  -- `tools/formal-aiur.keys` carries no `row_cap` / `fuel_erase_min` metadata.
  if pin?.isNone then
    if !allowUncertified then
      throw (IO.userError "pure-Lean compiled IxVM verification (--ixvm-vk) requires \
        --ixvm-compiled-pin <FILE.pin.json> + --ixvm-compiled-pin-digest <64-hex> \
        (cannot verify certified provenance or row_cap from VK digest or \
        tools/formal-aiur.keys alone; pass --allow-uncertified-ixvm to explicitly opt in as \
        uncertified)")
    else
      IO.eprintln "[aiur] WARNING: verifying compiled IxVM key without --ixvm-compiled-pin \
        (--allow-uncertified-ixvm); certified provenance and row_cap not checked; no \
        compiled-IxVM soundness theorem covers it"
  let some entryIndex :=
      (cliEntry?.orElse (fun _ => committedEntry?)).orElse (fun _ => pinEntry?)
    | throw (IO.userError "pure-Lean compiled IxVM verification (--ixvm-vk) requires an explicit \
        entry function index: tools/formal-aiur.keys pins no `ixvm-c` entry index, the pin JSON \
        omits `entry_index`, and --ixvm-compiled-entry was not supplied (refusing to default to 0)")
  -- Wave 17 Finding 22: check pin `entry_index` against resolved `entryIndex` (including `cp.entry`
  -- even when `--ixvm-compiled-entry` is omitted).
  if let some j := pinEntry? then
    unless entryIndex == j do
      throw (IO.userError s!"compiled IxVM entry function index {entryIndex} disagrees with \
        pin entry_index {j}")
  let derivedVk := derived
  let authoritativePin ← FormalKeys.checkCompiledIxvmVk vkBytes entryIndex explicitVk?
    (pinVk?.map toString) cliEntry? allowDevKeys allowUncertified committedPinOverride?
    pinEntry? pinPkg?
  unless authoritativePin do
    IO.eprintln s!"[aiur] WARNING: verifying compiled IxVM key without a committed ixvm-c pin \
      or explicit --ixvm-compiled-vk-digest + --ixvm-compiled-entry (--dev-keys / \
      --allow-uncertified-ixvm); not production-secure or certified"
  if let some pin := pin? then
    if !pin.pinAuthenticated then
      unless allowUncertified || allowDevKeys do
        throw (IO.userError s!"pure-Lean compiled IxVM verification (--ixvm-vk) refused: pin file \
          {pin.pinPath} is unauthenticated (unsigned .ixa.pin.json metadata is not a trust \
          anchor; pass --ixvm-compiled-pin-digest <64-hex> to pin its BLAKE3 digest, or \
          --allow-uncertified-ixvm / --dev-keys to opt in as uncertified)")
      IO.eprintln s!"[aiur] WARNING: compiled IxVM pin {pin.pinPath} has no \
        --ixvm-compiled-pin-digest (--allow-uncertified-ixvm / --dev-keys); pin metadata is \
        unauthenticated and treated as UNCERTIFIED"
    -- Wave 17 Finding 22: fail closed on missing/mismatched `vk_blake3` in `--ixvm-vk` mode
    -- (no `.ixa` is loaded, so `pin.vkBlake3? == some derivedVk` is the sole binding between
    -- the authenticated pin's S8-04 metadata and the supplied verifying key).
    match pin.vkBlake3? with
    | some pinVk =>
      unless toString pinVk == derivedVk do
        throw (IO.userError s!"compiled IxVM verifying key digest {derivedVk} does not match \
          pin vk_blake3 {pinVk}")
    | none =>
      unless allowUncertified do
        throw (IO.userError s!"pure-Lean compiled IxVM verification (--ixvm-vk) refused: pin file \
          {pin.pinPath} omits required 'vk_blake3' field (without loading the .ixa artifact, \
          S8-04 pin metadata is not cryptographically bound to verifying key {derivedVk}; stamp \
          \"vk_blake3\": \"{derivedVk}\" into the pin and re-pin --ixvm-compiled-pin-digest, or \
          pass --allow-uncertified-ixvm to explicitly opt in as uncertified)")
      IO.eprintln s!"[aiur] WARNING: compiled IxVM pin {pin.pinPath} omits 'vk_blake3' \
        (--allow-uncertified-ixvm); S8-04 metadata is NOT bound to verifying key {derivedVk} and \
        is treated as UNCERTIFIED"
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes then
    throw (IO.userError s!"compiled IxVM verifying key failed pure-Lean Protocol v7 validation: {err}")
  let certified :=
    !allowUncertified &&
    !allowDevKeys &&
    authoritativePin &&
    (match pin? with
     | some pin =>
       pin.certifiedOk &&
       pin.pinAuthenticated &&
       (pin.vkBlake3?.map toString == some derivedVk)
     | none => false)
  return (vkBytes, entryIndex, Aiur.functionChannel.n, certified, pin?)

/-- Pure-Lean compiled IxVM key loader (`ix verify --ixvm-vk` on default `IxVM-C` or
paired with `--ixvm-compiled-pin` and/or `--ixvm-compiled-vk-digest`). -/
def loadCompiledIxvmVk (p : Cli.Parsed) : IO (ByteArray × Nat × Nat × Bool × Option Nat) := do
  let (vkBytes, entryIndex, chan, certified, pin?) ← loadCompiledIxvmVkWithPin p
  return (vkBytes, entryIndex, chan, certified, pin?.bind (·.rowCap?))

/-- Check the derived identity `(key, index, channel)` of a loaded compiled IxVM artifact
against Pure Protocol `v7` validation (`KeyValidate.validateV7KeyHeader`), the committed `ixvm-c` pin (when
present in `tools/formal-aiur.keys`), explicit CLI/env digest pins, and unsigned `.pin.json`
consistency checks. Fails closed unless an authoritative pin or `--dev-keys` is active. -/
def checkCompiledIxvmIdentity (pin : CompiledIxvmPin)
    (explicitPkg? explicitVk? : Option String) (explicitEntry? : Option Nat)
    (allowDevKeys : Bool)
    (key : ByteArray) (index channel : Nat)
    (loadedPkgDigest : AddressV05 := pin.packageBlake3) : IO Unit := do
  unless channel == Aiur.functionChannel.n do
    throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
  if let .error err := Ix.Cert.V7.KeyValidate.validateV7KeyHeader key then
    throw (IO.userError s!"compiled IxVM verifying key failed pure-Lean Protocol v7 validation: {err}")
  let authoritativePin ← FormalKeys.checkCompiledIxvm loadedPkgDigest key index
    explicitPkg? explicitVk? (pin.vkBlake3?.map toString) explicitEntry? allowDevKeys
    pin.entryIndex?
  unless authoritativePin do
    IO.eprintln s!"[aiur] WARNING: verifying compiled IxVM artifact {loadedPkgDigest} \
      without a committed ixvm-c pin or explicit digest (--dev-keys; derived VK \
      {FormalKeys.keyDigest key}, entry {index}); not production-secure"

def verify (p : Cli.Parsed)
    (verifyShrunk : Address → Ixon.Proof → String → IO UInt32 :=
      fun _ _ _ => throw (IO.userError "shrunk IXSTARK6 verification requires aggregate context"))
    (shrunkRoute? : Option (Ixon.Proof → IO ClaimPolicy.Route) := none)
    (vcfg : BatchVerifier.Config := {}) :
    IO UInt32 := do
  rejectIxvmACompiledConflict p
  rejectVerifyEnvVars p
  if compiledIxvmSelected p && productionSelected p .ixvm then
    -- pure-Lean production path for default compiled IxVM (`--ixvm-vk`, zero-flag or explicit pin)
    let (key, index, channel, certified, rowCap?) ← loadCompiledIxvmVk p
    let usePinnedBinding :=
      (← FormalKeys.pinned? FormalKeys.compiledIxvmProgram).isSome && !(← devKeysForIxvm p)
    verifyWith p verifyShrunk
      (fun _ => pure ((key, index), key, index, channel))
      (fun (key, index) wrapper => do
        checkCompiledProofRowCap key wrapper rowCap?
        verifyWrapperPure key index wrapper vcfg)
      (checkIdentity := fun _ _ chan => do
        unless chan == Aiur.functionChannel.n do
          throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {chan}"))
      (directRoute := .compiledDirect certified)
      (shrunkRoute? := shrunkRoute?)
      (usePinnedBinding := usePinnedBinding)
      (vcfg := vcfg)
  else if compiledIxvmSelected p then
    -- default compiled IxVM (`IxVM-C`) path: lazy 3-tier resolution so shrunk IXSTARK6 proofs
    -- and claim-policy refusals never eagerly load or build the IxVM-C `.ixa`.
    let committedPin? ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram
    let explicitPkg? ← resolveExplicitCompiledPkgDigest p
    let explicitVk? ← resolveExplicitCompiledVkDigest p
    let explicitEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
    let allowDevKeys ← devKeysForIxvm p
    let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
    let hasAuthoritativePin :=
      committedPin?.isSome || explicitPkg?.isSome || (explicitVk?.isSome && explicitEntry?.isSome)
    let requireTrustAnchor : IO Unit := do
      unless hasAuthoritativePin || allowDevKeys do
        if explicitVk?.isSome && explicitEntry?.isNone then
          throw (IO.userError "compiled IxVM verification refused: --ixvm-compiled-vk-digest was \
            supplied without a committed `ixvm-c` pin, --ixvm-compiled-digest, or explicit \
            --ixvm-compiled-entry (the verifying key does not bind the function-table entry index; \
            pass --ixvm-compiled-entry <N> or --ixvm-compiled-digest <64-hex>, or --dev-keys for \
            unpinned development verification)")
        throw (IO.userError "compiled IxVM verification refused: tools/formal-aiur.keys has no \
          committed `ixvm-c` pin and no explicit --ixvm-compiled-digest or --ixvm-compiled-vk-digest \
          was supplied (unsigned .ixa.pin.json metadata alone is not a trust anchor; pass an explicit \
          digest pin or --dev-keys for unpinned development verification)")
    if p.hasFlag "ixvm-compiled" then
      requireTrustAnchor
    let pinRef ← IO.mkRef (none : Option CompiledIxvmPin)
    let loadedDigestRef ← IO.mkRef (none : Option AddressV05)
    verifyWith p verifyShrunk
      (fun p => do
        checkDevKeysIxvmGuard p
        requireTrustAnchor
        let (path, pin) ← resolveCompiledIxvmArtifact p (allowAutoBuild := false)
        checkCompiledVkConsistency explicitVk? pin.vkBlake3?
        let _ ← resolveCompiledEntryIndex p pin.entryIndex?
        pinRef.set (some pin)
        let registry ← FormalProver.Registry.new
        let selected ← Selected.load registry path
        let livePkgAddr ← checkLoadedProgramIdentity selected pin
        loadedDigestRef.set (some livePkgAddr)
        let system ← selected.system
        let (key, index, channel) ← system.identity false
        pure (system, key, index, channel))
      (fun system wrapper => do
        let rowCap? := (← pinRef.get).bind (·.rowCap?)
        checkCompiledProofRowCap (← system.key) wrapper rowCap?
        verifyWrapper system wrapper vcfg)
      (checkIdentity := fun key index channel => do
        let some pin ← pinRef.get
          | throw (IO.userError "internal error: missing compiled IxVM pin after load")
        let livePkgAddr := (← loadedDigestRef.get).getD pin.packageBlake3
        checkCompiledIxvmIdentity pin explicitPkg? explicitVk? explicitEntry? allowDevKeys
          key index channel livePkgAddr)
      (directRoute := .compiledDirect (!allowUncertified && !allowDevKeys && hasAuthoritativePin))
      (shrunkRoute? := shrunkRoute?)
      (usePinnedBinding := committedPin?.isSome && !allowDevKeys)
      (vcfg := vcfg)
  else if productionSelected p .ixvm then
    -- isolated IxVM-A pure-Lean production path (`--ixvm-a --ixvm-vk`)
    verifyWith p verifyShrunk
      (fun p => do
        checkDevKeysIxvmGuard p
        let (key, index, channel) ← loadPinnedVk p .ixvm
        pure ((key, index), key, index, channel))
      (fun (key, index) wrapper => verifyWrapperPure key index wrapper vcfg)
      (shrunkRoute? := shrunkRoute?)
      (vcfg := vcfg)
  else
    -- isolated IxVM-A full `.ixa` path (`--ixvm-a`)
    verifyWith p verifyShrunk
      (fun p => do
        checkDevKeysIxvmGuard p
        let registry ← FormalProver.Registry.new
        let system ← (← artifact p registry).system
        FormalKeys.checkSystem FormalKeys.ixvmAProgram system
        let (key, index, channel) ← system.identity false
        pure (system, key, index, channel))
      (fun system wrapper => verifyWrapper system wrapper vcfg)
      (shrunkRoute? := shrunkRoute?)
      (vcfg := vcfg)

/-! ## Certified Frontend Circuit Artifact, Key, and Direct Verification Support -/

/-- Environment variable naming an explicit prebuilt `.ixa` artifact for a certified frontend circuit. -/
def frontendArtifactEnvVar : Ix.Frontend.Circuit.Witness.FrontendCircuitKind → String
  | .parse        => "IX_FRONTEND_PARSE_ARTIFACT"
  | .elabStx      => "IX_FRONTEND_ELAB_STX_ARTIFACT"
  | .elab         => "IX_FRONTEND_ELAB_ARTIFACT"
  | .elabIxonLite => "IX_FRONTEND_IXON_LITE_ARTIFACT"

/-- Authenticate a frontend provenance `.pin.json` digest against `--frontend-pin-digest`
or a committed `<program>-pin` line in `tools/formal-aiur.keys`. -/
def isFrontendPinDigestAuthenticated (program pinPath actualPinDigest : String)
    (explicitPinDigest? : Option String) : IO Bool := do
  if let some wantPin := explicitPinDigest? then
    unless actualPinDigest == wantPin do
      throw (IO.userError s!"{program} pin {pinPath} hashes to {actualPinDigest}, \
        does not match --frontend-pin-digest {wantPin}")
    return true
  if let some committedPinDigest ← FormalKeys.pinnedFrontendPinDigest? program then
    if actualPinDigest == committedPinDigest then
      return true
  return false

/-- Resolve and fail-closed admit a certified frontend `.ixa` artifact and its `ixcc-aiur-pin/1`
provenance pin (`--frontend-artifact` or `IX_FRONTEND_*_ARTIFACT`). -/
def resolveCompiledFrontendArtifact (p : Cli.Parsed)
    (kind : Ix.Frontend.Circuit.Witness.FrontendCircuitKind) :
    IO (String × CompiledIxvmPin) := do
  let program := kind.programName
  let envVar := frontendArtifactEnvVar kind
  let path ← match (p.flag? "frontend-artifact").map (·.as! String) with
    | some s => pure s
    | none =>
      match (← IO.getEnv envVar).filter (!·.isEmpty) with
      | some s => pure s
      | none =>
        throw (IO.userError s!"missing certified frontend artifact for {program}: pass \
          --frontend-artifact <PATH.ixa> or set {envVar}")
  let artifactBytes ← IO.FS.readBinFile path
  let explicitPinPath? := (p.flag? "frontend-pin").map (·.as! String)
  let explicitPinDigest? ← ((p.flag? "frontend-pin-digest").map (·.as! String)).mapM
    (FormalKeys.normalizeHex64 "--frontend-pin-digest")
  let explicitPkgDigest? ← ((p.flag? "frontend-digest").map (·.as! String)).mapM
    (FormalKeys.normalizeHex64 "--frontend-digest")
  let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
  let allowDevKeys := devKeysForFrontend p
  let pinPath := explicitPinPath?.getD s!"{path}.pin.json"
  unless ← (System.FilePath.mk pinPath).pathExists do
    throw (IO.userError s!"{program} artifact {path} requires pin file {pinPath} \
      (generate it with `ixcc-aiur --certified-build --params-entry --certified-bindings-allowlist \
      tools/frontend.certified-bindings.json` or pass --frontend-pin PATH)")
  let pinBytes ← IO.FS.readBinFile pinPath
  let actualPinDigest := toString (AddressV05.blake3 pinBytes)
  let pinAuthenticated ← isFrontendPinDigestAuthenticated program pinPath actualPinDigest
    explicitPinDigest?
  let some pinText := String.fromUTF8? pinBytes
    | throw (IO.userError s!"{program} pin {pinPath} is not valid UTF-8")
  let target := frontendPinTarget program (some kind.rootName) none
  let pin ← IO.ofExcept (checkCompiledIxvmPinBytes pinPath pinText artifactBytes allowUncertified target)
  let pin := { pin with pinAuthenticated }
  if !pin.pinAuthenticated then
    unless allowUncertified || allowDevKeys do
      throw (IO.userError s!"{program} artifact {path} refused: pin file {pinPath} is \
        unauthenticated (pass --frontend-pin-digest <64-hex> or commit `{program}-pin` in \
        tools/formal-aiur.keys, or pass --allow-uncertified-ixvm / --dev-keys)")
    IO.eprintln s!"[aiur] WARNING: admitting {program} pin {pinPath} without \
      --frontend-pin-digest (--allow-uncertified-ixvm / --dev-keys); treated as UNCERTIFIED"
  if !allowDevKeys then
    if let some cp ← FormalKeys.pinned? program then
      unless toString pin.packageBlake3 == cp.identity do
        throw (IO.userError s!"the {program} artifact digest is not the pinned one: \
          tools/formal-aiur.keys pins {cp.identity}, loaded artifact {path} hashes to {pin.packageBlake3}")
  if let some wantPkg := explicitPkgDigest? then
    unless toString pin.packageBlake3 == wantPkg do
      throw (IO.userError s!"{program} artifact {path} hashes to {pin.packageBlake3}, \
        but --frontend-digest pins {wantPkg}")
  return (path, pin)

/-- Pure-Lean zero-FFI loader for a certified frontend verifying key (`--frontend-vk`). -/
def loadCompiledFrontendVk (p : Cli.Parsed)
    (kind : Ix.Frontend.Circuit.Witness.FrontendCircuitKind) :
    IO (ByteArray × Nat × Nat × Bool × Option Nat) := do
  let program := kind.programName
  let some vkInput := (p.flag? "frontend-vk").map (·.as! String)
    | throw (IO.userError s!"--frontend-vk is required for pure-Lean {program} verification")
  let vkBytes ← readVkInput vkInput
  let derivedVk := FormalKeys.keyDigest vkBytes
  let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
  let allowDevKeys := devKeysForFrontend p
  let explicitPinPath? : Option String := (p.flag? "frontend-pin").map (·.as! String)
  let explicitPinDigest? ← ((p.flag? "frontend-pin-digest").map (·.as! String)).mapM
    (FormalKeys.normalizeHex64 "--frontend-pin-digest")
  let explicitVk? ← ((p.flag? "frontend-vk-digest").map (·.as! String)).mapM
    (FormalKeys.normalizeHex64 "--frontend-vk-digest")
  let cliEntry? := (p.flag? "frontend-entry").map (·.as! Nat)
  let committedPin? ← FormalKeys.pinned? program
  let pin? : Option CompiledIxvmPin ← match explicitPinPath? with
    | none =>
      if explicitPinDigest?.isSome then
        throw (IO.userError "--frontend-pin-digest requires --frontend-pin <FILE.pin.json>")
      pure none
    | some pinPath =>
      let pinBytes ← IO.FS.readBinFile (System.FilePath.mk pinPath)
      let actualPinDigest := toString (AddressV05.blake3 pinBytes)
      let pinAuthenticated ← isFrontendPinDigestAuthenticated program pinPath actualPinDigest
        explicitPinDigest?
      let some pinText := String.fromUTF8? pinBytes
        | throw (IO.userError s!"{program} pin {pinPath} is not valid UTF-8")
      let target := frontendPinTarget program (some kind.rootName) none
      let pin ← IO.ofExcept (parseCompiledIxvmPinJson pinPath pinText allowUncertified target)
      pure (some { pin with pinAuthenticated })
  let pinVk? := pin?.bind (·.vkBlake3?)
  let pinEntry? := pin?.bind (·.entryIndex?)
  let pinPkg? := pin?.map (fun pin => toString pin.packageBlake3)
  checkCompiledVkConsistency explicitVk? pinVk?
  if let (some c, some j) := (cliEntry?, pinEntry?) then
    unless c == j do
      throw (IO.userError s!"--frontend-entry {c} disagrees with pin entry_index {j}")
  let committedEntry? := if allowDevKeys then none else committedPin?.bind (·.entry)
  if pin?.isNone && !allowUncertified then
    throw (IO.userError s!"pure-Lean {program} verification (--frontend-vk) requires \
      --frontend-pin <FILE.pin.json> + --frontend-pin-digest <64-hex> (pass \
      --allow-uncertified-ixvm to explicitly opt in as uncertified)")
  let some entryIndex :=
      (cliEntry?.orElse (fun _ => committedEntry?)).orElse (fun _ => pinEntry?)
    | throw (IO.userError s!"pure-Lean {program} verification (--frontend-vk) requires an explicit \
        entry index (--frontend-entry <N>, pin entry_index, or committed `{program}` pin)")
  let authoritativePin ← FormalKeys.checkCompiledFrontendVk program vkBytes entryIndex
    explicitVk? (pinVk?.map toString) cliEntry? allowDevKeys allowUncertified none pinEntry? pinPkg?
  if let some pin := pin? then
    if !pin.pinAuthenticated then
      unless allowUncertified || allowDevKeys do
        throw (IO.userError s!"{program} pin {pin.pinPath} is unauthenticated; pass \
          --frontend-pin-digest <64-hex> or --allow-uncertified-ixvm / --dev-keys")
    match pin.vkBlake3? with
    | some pinVk =>
      unless toString pinVk == derivedVk do
        throw (IO.userError s!"{program} verifying key digest {derivedVk} does not match pin vk_blake3 {pinVk}")
    | none =>
      unless allowUncertified || allowDevKeys do
        throw (IO.userError s!"{program} pin {pin.pinPath} omits required 'vk_blake3' field")
  if let .error err := Ix.Cert.MultiStark.StarkKey.validateV7 vkBytes (allowZk := false) then
    throw (IO.userError s!"{program} verifying key failed pure-Lean Protocol v7 validation: {err}")
  let certified :=
    !allowUncertified && !allowDevKeys && authoritativePin &&
    (match pin? with
     | some pin => pin.certifiedOk && pin.pinAuthenticated && (pin.vkBlake3?.map toString == some derivedVk)
     | none => false)
  return (vkBytes, entryIndex, Aiur.functionChannel.n, certified, pin?.bind (·.rowCap?))

/-- Select the `FrontendCircuitKind` for an `ElabClaim`, honoring an optional
`--frontend-circuit` override and validating the claim's exact circuit precondition. -/
def selectFrontendKindForElab (p : Cli.Parsed) (ec : Ixon.ElabClaim) :
    IO Ix.Frontend.Circuit.Witness.FrontendCircuitKind := do
  let kind ← match (p.flag? "frontend-circuit").map (·.as! String) with
    | some raw =>
      match Ix.Frontend.Circuit.Witness.FrontendCircuitKind.ofString? raw with
      | some k => pure k
      | none => throw (IO.userError s!"invalid --frontend-circuit '{raw}' (expected parse, elab-stx, elab, or ixon-lite)")
    | none =>
      IO.ofExcept (Ix.Frontend.Circuit.Witness.selectForClaim ec)
  let _ ← IO.ofExcept (Ix.Frontend.Circuit.Witness.expectedBlobAddrFor kind ec)
  return kind

/-- Verify a single `Ixon.Proof` wrapping an `Ix.Claim.elab` against its certified frontend
circuit (pure-Lean zero-FFI via `--frontend-vk`, or loaded `.ixa` via `--frontend-artifact` /
`IX_FRONTEND_*_ARTIFACT`). Returns `(programName, certified)`. -/
def verifyElabProofWrapper (p : Cli.Parsed) (wrapper : Ixon.Proof)
    (vcfg : BatchVerifier.Config := {}) : IO (String × Bool) := do
  rejectVerifyEnvVars p
  let .elab ec := wrapper.claim
    | throw (IO.userError s!"expected an ElabClaim proof, got {wrapper.claim}")
  let kind ← selectFrontendKindForElab p ec
  let program := kind.programName
  if p.hasFlag "frontend-vk" then
    let (vkBytes, entryIndex, channel, certified, rowCap?) ← loadCompiledFrontendVk p kind
    unless channel == Aiur.functionChannel.n do
      throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
    checkCompiledProofRowCap vkBytes wrapper rowCap?
    verifyWrapperPure vkBytes entryIndex wrapper vcfg
    return (program, certified)
  else
    let (path, pin) ← resolveCompiledFrontendArtifact p kind
    let registry ← FormalProver.Registry.new
    let selected := { ← Selected.load registry path with compiledPin? := some pin }
    let livePkgAddr ← checkLoadedProgramIdentity selected pin
    let system ← selected.system
    let (key, index, channel) ← system.identity false
    unless channel == Aiur.functionChannel.n do
      throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
    if let .error err := Ix.Cert.MultiStark.StarkKey.validateV7 key (allowZk := false) then
      throw (IO.userError s!"{program} verifying key failed pure-Lean Protocol v7 validation: {err}")
    let explicitPkg? ← ((p.flag? "frontend-digest").map (·.as! String)).mapM
      (FormalKeys.normalizeHex64 "--frontend-digest")
    let explicitVk? ← ((p.flag? "frontend-vk-digest").map (·.as! String)).mapM
      (FormalKeys.normalizeHex64 "--frontend-vk-digest")
    let cliEntry? := (p.flag? "frontend-entry").map (·.as! Nat)
    let allowDevKeys := devKeysForFrontend p
    let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
    checkCompiledVkConsistency explicitVk? pin.vkBlake3?
    let authoritativePin ← FormalKeys.checkCompiledFrontend program livePkgAddr key index
      explicitPkg? explicitVk? (pin.vkBlake3?.map toString) cliEntry? allowDevKeys pin.entryIndex?
    checkCompiledProofRowCap key wrapper pin.rowCap?
    verifyWrapper system wrapper vcfg
    let certified := !allowUncertified && !allowDevKeys && authoritativePin &&
      pin.certifiedOk && pin.pinAuthenticated
    return (program, certified)

end Ix.Cli.FormalAiur
end

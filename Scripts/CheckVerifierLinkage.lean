import Lean

/-! # Verifier Binary Linkage & Build Hygiene Audit (`Scripts/CheckVerifierLinkage.lean`)

Reproducible audit check verifying that Ix's verifier crates and standalone
verifier executables link neither CUDA nor prover-cache machinery, and that
verification paths keep disk caches and custom-exporter overrides fail-closed:

1. **Cargo feature graph (`cargo tree -e features`):**
   - `stark-verifier` and `stark-shrinker` (default features) pull in neither
     CUDA features/crates (`cuda`, `cudarc`, `sppark`, `icicle`) nor prover/
     orchestration/codegen crates (`ix-prover`, `aggregate-controller`,
     `aiur-tracegen`, `formal-generated`, `ix-proof-compression`).
   - `ix-ffi` (default CPU features) pulls in zero `cuda` features.
2. **Verifier env-var / cache fail-closed invariants:**
   - `Ix/Cli/BatchVerifier.lean` defaults `Config.mode` to `.lean`, carries zero
     module-level `initialize` hooks, and contains no disk key-check cache
     (`IX_KEY_CHECK_CACHE` / `cachedKeyCheck` removed, `L5`).
   - `crates/ffi/src/shrinker.rs` retires all legacy Protocol `v6` shrinker and
     `wide_export` FFI entry points fail-closed (`RETIRED_V6_SHRINKER_ERR` /
     `RETIRED_V6_VK_ERR`), keeps removed `IX_WIDE_EXPORT_CACHE` /
     `resolve_wide_exporter` absent, and enforces pinned VKs in
     `verify_v7_certiwhir` (`WhirD2Compressor::verify_production_envelope(..., true)`).
   - `crates/stark-shrinker/src/params.rs` rejects GPU device requests on
     CPU-only builds (`if device.is_some() && !cfg!(feature = "cuda")`).
3. **Built ELF binary linkage (`ldd` + `nm`, Linux):**
   - Standalone verifier/checker binaries (`ixck`, `verify-multistark`,
     `kernel-check-ixe` when present in `.lake/build/bin/` or passed via
     `--standalone <path>`): zero dynamic CUDA libraries and zero static
     CUDA / `ProverKeyCache` / `ix_prover` symbols.
   - Unified CPU `ix` binary (when present in `.lake/build/bin/ix` or passed
     via `--unified <path>`, unless `--allow-cuda-unified` is given): zero
     dynamic CUDA libraries (`libcuda`, `libcudart`, `libmulti_stark_cuda`,
     `libix_bn254_cuda`, `libicicle`). Note that `ix` bundles both `ix prove`
     and `ix verify` in one executable, so static prover symbols reside in
     `libix_ffi_net.a` for `ix prove`; standalone verification without prover
     linkage is provided by `ixck`, `verify-multistark`, and the pure-Lean
     `ix verify --ixvm-vk` / `--aggr-vk` path.

Usage:
  `lake env lean --run Scripts/CheckVerifierLinkage.lean [--check | --self-test | --help]`
  `  [--standalone <bin>]... [--unified <bin>]... [--require-binaries] [--allow-cuda-unified]`
-/

namespace CheckVerifierLinkage

open System

def usage : String :=
  "usage: lake env lean --run Scripts/CheckVerifierLinkage.lean [options]\n\n" ++
  "Options:\n" ++
  "  --check               Run crate feature graph, cache-gate, and ELF linkage checks (default)\n" ++
  "  --self-test           Run matcher positive/negative self-tests only\n" ++
  "  --standalone <path>   Inspect an additional standalone verifier/checker binary (ldd + nm)\n" ++
  "  --unified <path>      Inspect an additional unified CLI binary (ldd + nm -D)\n" ++
  "  --require-binaries    Fail if no built binaries are found to inspect\n" ++
  "  --allow-cuda-unified  Skip dynamic CUDA check on unified `ix` (for CUDA prover builds)\n" ++
  "  --help, -h            Print this help message"

def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def lowerAscii (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

def hasSubstrCI (haystack needle : String) : Bool :=
  hasSubstr (lowerAscii haystack) (lowerAscii needle)

/-- Forbidden substrings in `cargo tree -e features` for pure verifier crates
(`stark-verifier`, `stark-shrinker`). -/
def forbiddenVerifierTreePatterns : List String := [
  "feature \"cuda\"",
  "cudarc",
  "sppark",
  "icicle",
  "ix-prover",
  "aggregate-controller",
  "aiur-tracegen",
  "formal-generated",
  "ix-proof-compression"
]

/-- Forbidden substrings in `cargo tree -e features` for CPU-default `ix-ffi`. -/
def forbiddenCpuFfiTreePatterns : List String := [
  "feature \"cuda\"",
  "cudarc",
  "sppark",
  "icicle"
]

/-- Forbidden dynamic shared-library / symbol substrings for CPU verifier binaries. -/
def forbiddenDynamicCudaPatterns : List String := [
  "libcuda",
  "libcudart",
  "libcublas",
  "libnvrtc",
  "libnccl",
  "libmulti_stark_cuda",
  "libix_bn254_cuda",
  "libicicle"
]

/-- Forbidden static symbol substrings in standalone verifier/checker binaries
(`ixck`, `verify-multistark`, `kernel-check-ixe`). -/
def forbiddenStandaloneSymbolPatterns : List String := [
  "libcuda",
  "libcudart",
  "cublas",
  "proverkeycache",
  "prover_key_cache",
  "ix_prover",
  "aggregate_controller"
]

def matchingLines (output : String) (patterns : List String) : List String := Id.run do
  let mut hits : List String := []
  for rawLine in output.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    for pat in patterns do
      if hasSubstrCI line pat then
        hits := hits ++ [s!"[{pat}] {line}"]
        break
  return hits

def checkVerifierTreeOutput (crateName treeOut : String) : List String :=
  (matchingLines treeOut forbiddenVerifierTreePatterns).map
    (fun hit => s!"cargo tree ({crateName}): forbidden dependency/feature {hit}")

def checkCpuFfiTreeOutput (treeOut : String) : List String :=
  (matchingLines treeOut forbiddenCpuFfiTreePatterns).map
    (fun hit => s!"cargo tree (ix-ffi default): forbidden CUDA dependency/feature {hit}")

def checkDynamicCudaOutput (label lddOrNmOut : String) : List String :=
  (matchingLines lddOrNmOut forbiddenDynamicCudaPatterns).map
    (fun hit => s!"{label}: forbidden dynamic CUDA linkage {hit}")

def checkStandaloneSymbolsOutput (label nmOut : String) : List String :=
  (matchingLines nmOut forbiddenStandaloneSymbolPatterns).map
    (fun hit => s!"{label}: forbidden prover/CUDA symbol {hit}")

def selfCheck : IO Unit := do
  -- Positive controls (clean outputs must pass)
  let cleanTree :=
    "stark-verifier v0.1.0\n├── aiur feature \"stark\"\n├── multi-stark feature \"default\"\n└── stark-key v0.1.0\n"
  unless (checkVerifierTreeOutput "stark-verifier" cleanTree).isEmpty do
    throw <| IO.userError "self-test failed: clean stark-verifier tree rejected"
  let cleanLdd :=
    "\tlinux-vdso.so.1\n\tlibc.so.6 => /lib/x86_64-linux-gnu/libc.so.6\n\tlibm.so.6 => /lib/x86_64-linux-gnu/libm.so.6\n"
  unless (checkDynamicCudaOutput "ixck" cleanLdd).isEmpty do
    throw <| IO.userError "self-test failed: clean ldd output rejected"
  let cleanNm :=
    "0000000000401000 T main\n0000000000402000 T lp_ix_Ix_Kernel_Admission_checkBytes\n"
  unless (checkStandaloneSymbolsOutput "ixck" cleanNm).isEmpty do
    throw <| IO.userError "self-test failed: clean nm output rejected"

  -- Negative controls (injected CUDA or prover cache must be caught)
  let badTreeCuda :=
    "stark-verifier v0.1.0\n└── aiur feature \"cuda\"\n"
  if (checkVerifierTreeOutput "stark-verifier" badTreeCuda).isEmpty then
    throw <| IO.userError "self-test missed negative control: aiur feature \"cuda\""
  let badTreeProver :=
    "stark-shrinker v0.1.0\n└── ix-prover v0.1.0\n"
  if (checkVerifierTreeOutput "stark-shrinker" badTreeProver).isEmpty then
    throw <| IO.userError "self-test missed negative control: ix-prover in stark-shrinker"
  let badFfiCuda :=
    "ix-ffi v0.1.0\n└── multi-stark feature \"cuda\"\n"
  if (checkCpuFfiTreeOutput badFfiCuda).isEmpty then
    throw <| IO.userError "self-test missed negative control: multi-stark feature \"cuda\" in ix-ffi"
  let badLdd :=
    "\tlibmulti_stark_cuda.so => /tmp/lib/libmulti_stark_cuda.so\n\tlibcuda.so.1 => /usr/lib/libcuda.so.1\n"
  if (checkDynamicCudaOutput "ix" badLdd).isEmpty then
    throw <| IO.userError "self-test missed negative control: libcuda in ldd"
  let badNm :=
    "000000001384fc80 t _RINv...ProverKeyCache23new_system_with_outcome...ix_prover\n"
  if (checkStandaloneSymbolsOutput "ixck" badNm).isEmpty then
    throw <| IO.userError "self-test missed negative control: ProverKeyCache in standalone binary"

partial def findRepoRoot (dir : FilePath) : IO FilePath := do
  if ← (dir / "lakefile.lean").pathExists then
    return dir
  match dir.parent with
  | some parent =>
    if parent == dir then
      throw <| IO.userError "could not locate repository root (lakefile.lean)"
    findRepoRoot parent
  | none =>
    throw <| IO.userError "could not locate repository root (lakefile.lean)"

def runOut (cmd : String) (args : Array String) (cwd : Option FilePath := none) :
    IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd }

def checkSourceGuards (repo : FilePath) : IO (List String) := do
  let mut errs : List String := []
  let batchPath := repo / "Ix" / "Cli" / "BatchVerifier.lean"
  let batchSrc ← IO.FS.readFile batchPath
  if hasSubstr batchSrc "IO.getEnv \"IX_KEY_CHECK_CACHE\"" || hasSubstr batchSrc "cachedKeyCheck" then
    errs := errs ++ [s!"{batchPath}: removed disk key-check cache (IX_KEY_CHECK_CACHE / cachedKeyCheck) reappeared (L5)"]
  unless hasSubstr batchSrc "mode : Mode := .lean" do
    errs := errs ++ [s!"{batchPath}: BatchVerifier.Config.mode must default to .lean"]
  if hasSubstr batchSrc "initialize " then
    errs := errs ++ [s!"{batchPath}: module-level `initialize` hook forbidden"]

  let shrinkerFfiPath := repo / "crates" / "ffi" / "src" / "shrinker.rs"
  let shrinkerFfiSrc ← IO.FS.readFile shrinkerFfiPath
  if hasSubstr shrinkerFfiSrc "IX_WIDE_EXPORT_CACHE" || hasSubstr shrinkerFfiSrc "resolve_wide_exporter" then
    errs := errs ++ [s!"{shrinkerFfiPath}: retired v6 wide_export cache (IX_WIDE_EXPORT_CACHE / resolve_wide_exporter) reappeared"]
  unless hasSubstr shrinkerFfiSrc "LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)" &&
      hasSubstr shrinkerFfiSrc "LeanIOResult::error_string(RETIRED_V6_VK_ERR)" &&
      hasSubstr shrinkerFfiSrc "WhirD2Compressor::verify_production_envelope(" &&
      hasSubstr shrinkerFfiSrc "require_pinned_vk," do
    errs := errs ++ [s!"{shrinkerFfiPath}: retired v6 fail-closed stubs or pinned Option D2 CertiWHIR verification guard missing"]

  let paramsPath := repo / "crates" / "stark-shrinker" / "src" / "params.rs"
  let paramsSrc ← IO.FS.readFile paramsPath
  unless hasSubstr paramsSrc "if device.is_some() && !cfg!(feature = \"cuda\")" do
    errs := errs ++ [s!"{paramsPath}: CPU-only build GPU device guard missing"]

  return errs

def checkCargoFeatureGraph (repo : FilePath) : IO (List String) := do
  let mut errs : List String := []
  for pkg in ["stark-verifier", "stark-shrinker"] do
    let out ← runOut "cargo" #["tree", "-e", "features", "-p", pkg] (cwd := some repo)
    if out.exitCode != 0 then
      errs := errs ++ [s!"cargo tree -p {pkg} failed (exit {out.exitCode}): {out.stderr.trimAscii}"]
    else
      errs := errs ++ checkVerifierTreeOutput pkg out.stdout

  let ffiOut ← runOut "cargo" #["tree", "-e", "features", "-p", "ix-ffi"] (cwd := some repo)
  if ffiOut.exitCode != 0 then
    errs := errs ++ [s!"cargo tree -p ix-ffi failed (exit {ffiOut.exitCode}): {ffiOut.stderr.trimAscii}"]
  else
    errs := errs ++ checkCpuFfiTreeOutput ffiOut.stdout

  return errs

/-- Run `nm` (or `nm -D` when `dynamic := true`) and filter matching lines
with `grep -iE`, failing closed if `nm` exits non-zero, reports `no symbols`,
returns an empty symbol table, or if `grep` exits with an error (`>= 2`). -/
def runNmFiltered (bin : FilePath) (regex : String) (dynamic : Bool := false) :
    IO (Except String String) := do
  let nmFlag := if dynamic then "-D" else ""
  let script :=
    "set -u\n" ++
    "symfile=$(mktemp) || exit 1\n" ++
    "errfile=$(mktemp) || { rm -f \"$symfile\"; exit 1; }\n" ++
    "trap 'rm -f \"$symfile\" \"$errfile\"' EXIT\n" ++
    "if [ -n \"$3\" ]; then nm \"$3\" \"$1\" >\"$symfile\" 2>\"$errfile\"; else nm \"$1\" >\"$symfile\" 2>\"$errfile\"; fi\n" ++
    "rc=$?\n" ++
    "if [ \"$rc\" -ne 0 ]; then\n" ++
    "  cat \"$errfile\" >&2\n" ++
    "  exit \"$rc\"\n" ++
    "fi\n" ++
    "if grep -qi 'no symbols' \"$errfile\"; then\n" ++
    "  cat \"$errfile\" >&2\n" ++
    "  exit 3\n" ++
    "fi\n" ++
    "if [ ! -s \"$symfile\" ]; then\n" ++
    "  cat \"$errfile\" >&2\n" ++
    "  echo \"nm returned empty symbol table (stripped binary?)\" >&2\n" ++
    "  exit 3\n" ++
    "fi\n" ++
    "grep -iE \"$2\" \"$symfile\"\n" ++
    "grc=$?\n" ++
    "if [ \"$grc\" -eq 0 ] || [ \"$grc\" -eq 1 ]; then\n" ++
    "  exit 0\n" ++
    "else\n" ++
    "  echo \"grep failed with exit code $grc\" >&2\n" ++
    "  exit \"$grc\"\n" ++
    "fi\n"
  let out ← runOut "bash" #["-c", script, "_", bin.toString, regex, nmFlag]
  if out.exitCode != 0 then
    let flagStr := if dynamic then " -D" else ""
    let detail := out.stderr.trimAscii.toString
    let suffix := if detail.isEmpty then "" else s!": {detail}"
    return .error s!"nm{flagStr} {bin} failed (exit {out.exitCode}){suffix}"
  return .ok out.stdout

def checkStandaloneBinary (bin : FilePath) : IO (List String) := do
  let mut errs : List String := []
  let ldd ← runOut "ldd" #[bin.toString]
  if ldd.exitCode != 0 then
    errs := errs ++ [s!"ldd {bin} failed (exit {ldd.exitCode}): {ldd.stderr.trimAscii}"]
  else
    errs := errs ++ checkDynamicCudaOutput s!"ldd({bin})" ldd.stdout

  -- Pre-filter `nm` output with `grep -iE` so inspecting 150+ MB unstripped ELFs
  -- stays sub-second under interpreted `lean --run`, then run the pure matcher.
  -- `runNmFiltered` keeps `nm`'s exit code and stderr separate from `grep`'s
  -- no-match status (1) so stripped/empty/corrupt binaries always fail closed.
  let symRegex :=
    "libcuda|libcudart|cublas|nvrtc|nccl|proverkeycache|prover_key_cache|ix_prover|aggregate_controller"
  match ← runNmFiltered bin symRegex (dynamic := false) with
  | .error e => errs := errs ++ [e]
  | .ok stdout => errs := errs ++ checkStandaloneSymbolsOutput s!"nm({bin})" stdout

  return errs

def checkUnifiedBinary (bin : FilePath) (allowCuda : Bool) : IO (List String) := do
  if allowCuda then return []
  let mut errs : List String := []
  let ldd ← runOut "ldd" #[bin.toString]
  if ldd.exitCode != 0 then
    errs := errs ++ [s!"ldd {bin} failed (exit {ldd.exitCode}): {ldd.stderr.trimAscii}"]
  else
    errs := errs ++ checkDynamicCudaOutput s!"ldd({bin})" ldd.stdout

  let cudaRegex :=
    "libcuda|libcudart|libcublas|libnvrtc|libnccl|libmulti_stark_cuda|libix_bn254_cuda|libicicle"
  match ← runNmFiltered bin cudaRegex (dynamic := true) with
  | .error e => errs := errs ++ [e]
  | .ok stdout => errs := errs ++ checkDynamicCudaOutput s!"nm-D({bin})" stdout

  return errs

structure Config where
  selfTestOnly : Bool := false
  help : Bool := false
  requireBinaries : Bool := false
  allowCudaUnified : Bool := false
  extraStandalone : Array FilePath := #[]
  extraUnified : Array FilePath := #[]

def parseArgs (args : List String) : Except String Config :=
  go args {}
where
  go : List String → Config → Except String Config
    | [], cfg => .ok cfg
    | "--check" :: rest, cfg => go rest cfg
    | "--self-test" :: rest, cfg => go rest { cfg with selfTestOnly := true }
    | "--help" :: rest, cfg | "-h" :: rest, cfg => go rest { cfg with help := true }
    | "--require-binaries" :: rest, cfg => go rest { cfg with requireBinaries := true }
    | "--allow-cuda-unified" :: rest, cfg => go rest { cfg with allowCudaUnified := true }
    | "--standalone" :: p :: rest, cfg =>
      go rest { cfg with extraStandalone := cfg.extraStandalone.push p }
    | "--unified" :: p :: rest, cfg =>
      go rest { cfg with extraUnified := cfg.extraUnified.push p }
    | other :: _, _ => .error s!"unexpected argument: {other}"

end CheckVerifierLinkage

open System CheckVerifierLinkage in
def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}\n{usage}"
      return 2
  if cfg.help then
    IO.println usage
    return 0
  selfCheck
  if cfg.selfTestOnly then
    IO.println "Verifier linkage audit self-test passed."
    return 0

  let repo ← findRepoRoot (← IO.currentDir)
  let mut errs : List String := []

  errs := errs ++ (← checkSourceGuards repo)
  errs := errs ++ (← checkCargoFeatureGraph repo)

  let binDir := repo / ".lake" / "build" / "bin"
  let defaultStandalone : Array FilePath := #[
    binDir / "ixck",
    binDir / "verify-multistark",
    binDir / "kernel-check-ixe"
  ]
  let defaultUnified : Array FilePath := #[binDir / "ix"]

  let mut checkedBins : Array String := #[]
  if System.Platform.isLinux then
    for bin in defaultStandalone do
      if ← bin.pathExists then
        checkedBins := checkedBins.push s!"standalone:{bin}"
        errs := errs ++ (← checkStandaloneBinary bin)
    for bin in cfg.extraStandalone do
      if ← bin.pathExists then
        checkedBins := checkedBins.push s!"standalone:{bin}"
        errs := errs ++ (← checkStandaloneBinary bin)
      else
        errs := errs ++ [s!"standalone binary not found: {bin}"]
    for bin in defaultUnified do
      if ← bin.pathExists then
        checkedBins := checkedBins.push s!"unified:{bin}"
        errs := errs ++ (← checkUnifiedBinary bin cfg.allowCudaUnified)
    for bin in cfg.extraUnified do
      if ← bin.pathExists then
        checkedBins := checkedBins.push s!"unified:{bin}"
        errs := errs ++ (← checkUnifiedBinary bin cfg.allowCudaUnified)
      else
        errs := errs ++ [s!"unified binary not found: {bin}"]
    if cfg.requireBinaries && checkedBins.isEmpty then
      errs := errs ++ ["no built binaries found under .lake/build/bin (pass --standalone/--unified or build ix/ixck/verify-multistark)"]
  else if cfg.requireBinaries then
    errs := errs ++ ["ELF ldd/nm binary inspection requires Linux"]

  if errs.isEmpty then
    let binSummary :=
      if checkedBins.isEmpty then "no ELF binaries present (crate graph + source guards checked)"
      else s!"checked {checkedBins.size} ELF binaries ({", ".intercalate checkedBins.toList})"
    IO.println s!"Verifier linkage audit passed: stark-verifier/stark-shrinker/ix-ffi feature graphs clean, cache/env guards fail-closed, {binSummary}."
    return 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    IO.eprintln s!"Verifier linkage audit failed with {errs.length} violation(s)."
    return 1

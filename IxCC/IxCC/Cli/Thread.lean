import IxCC.X86.Exe.Thread.Proof
import IxCC.Sys.Thread.Par

/-!
# Certified Multi-Core ELF64 CLI Handler (`IxCC.Cli.Thread`)

Self-contained CLI module for building and verifying standalone, zero-libc, seccomp-confined
multi-core Linux x86-64 executables (`IxCC.X86.Exe.ThreadShell`) with optional C2 read-only
shared input (`PF_R` at `sharedInputBase = 0x0C00_0000`) and hardware-enforced 4 KiB unmapped
MMU guard pages.

Designed with zero circular imports on `IxCC.Cli` so landing into `IxCC/Cli.lean` requires
only a 3-line hook:
```lean
-- In IxCC/Cli.lean:
--   import IxCC.Cli.Thread
--   if cmd == "thread-exe" || cmd == "--threads" then return ← IxCC.Cli.Thread.runThreadExe rest
```

### Usage
```text
ixcc thread-exe --obj WORKER.o -o OUT.elf
    [--root NAME] [--arity 2..5] [--reduce sum|xor]
    [--threads 1..64] [--max-threads 1..64]
    [--stack BYTES | --stack-mb N] [--region BYTES | --region-mb N]
    [--shared-input FILE] [--stats]
ixcc thread-exe verify OUT.elf [--stats]
```

### Exit Statuses (aligned with `IxCC.Cli.Outcome`)
- `0`: success (certified executable written atomically, or verified cleanly)
- `1`: declined / certification refused (`ThreadShell.writeChecked`)
- `2`: usage error (malformed flags, path clash, or unreadable input file)
- `3`: rejected (independent ELF verification of an existing binary failed)
-/

set_option autoImplicit false

namespace IxCC.Cli.Thread

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open System

/-! ## CLI Options & Usage -/

/-- Parsed command-line mode for `IxCC.Cli.Thread`. -/
inductive ThreadCommand where
  | build
  | verify (exePath : FilePath)
  | help
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parsed options for `runThreadExe`. -/
structure ThreadOptions where
  command : ThreadCommand := .build
  objPath : Option FilePath := none
  outPath : Option FilePath := none
  sharedInputPath : Option FilePath := none
  rootName : String := "worker"
  arity : Nat := 3
  reduce : ReduceOp := .sum
  maxThreads : Nat := 24
  stackBytes : Nat := 8 * 2 ^ 20
  regionBytes : Nat := 512 * 2 ^ 20
  stats : Bool := false
  deriving Inhabited

def usage : String :=
  "\n".intercalate [
    "usage:",
    "  ixcc thread-exe --obj WORKER.o -o OUT.elf",
    "      [--root NAME] [--arity 2..5] [--reduce sum|xor]",
    "      [--threads 1..64 | --max-threads 1..64]",
    "      [--stack BYTES | --stack-mb N] [--region BYTES | --region-mb N]",
    "      [--shared-input FILE] [--stats]",
    "  ixcc thread-exe verify OUT.elf [--stats]",
    "notes:",
    "  --root NAME          worker export name (default: worker; auto-prefixed with cx_)",
    "  --arity 2..5         worker arity including (nThreads, tid) (default: 3)",
    "  --reduce sum|xor     wrapping 64-bit reduction across worker results (default: sum)",
    "  --threads 1..64      maximum runtime thread slots (alias: --max-threads, default: 24)",
    "  --shared-input FILE  map frozen read-only input ByteArray PF_R at 0x0C000000 (C2, zero-copy)",
    "  exit status: 0 success, 1 declined, 2 usage error, 3 verification rejected"
  ]

/-- Canonicalize a worker export symbol name (`"worker"` → `"cx_worker"`). -/
def normalizeRoot (name : String) : String :=
  if name.startsWith "cx_" then name else "cx_" ++ name

/-- Normalized path key for refusing output-overwrites-input clashes. -/
def pathKey (f : FilePath) : String :=
  let parts := (f.toString.splitOn "/").filter fun c => c != "." && c != ""
  (if f.toString.startsWith "/" then "/" else "") ++ "/".intercalate parts

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag}: expected non-negative integer, got {val}"

private def parseReduce (val : String) : Except String ReduceOp :=
  match val with
  | "sum" => .ok .sum
  | "xor" => .ok .xor
  | other => .error s!"--reduce: expected sum or xor, got {other}"

private def parseVerifyArgs (exe : Option FilePath) (stats : Bool) :
    List String → Except String ThreadOptions
  | [] =>
      match exe with
      | some p => .ok { command := .verify p, stats }
      | none => .error "verify: missing executable path"
  | "--stats" :: rest => parseVerifyArgs exe true rest
  | "-h" :: _ | "--help" :: _ => .ok { command := .help }
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"verify: unknown option {arg}"
      else
        match exe with
        | none => parseVerifyArgs (some ⟨arg⟩) stats rest
        | some _ => .error s!"verify: unexpected argument {arg}"

private def parseBuildArgs (opts : ThreadOptions) : List String → Except String ThreadOptions
  | [] => .ok opts
  | "-h" :: _ | "--help" :: _ => .ok { opts with command := .help }
  | "--obj" :: p :: rest => parseBuildArgs { opts with objPath := some ⟨p⟩ } rest
  | "-o" :: p :: rest => parseBuildArgs { opts with outPath := some ⟨p⟩ } rest
  | "--out" :: p :: rest => parseBuildArgs { opts with outPath := some ⟨p⟩ } rest
  | "--exe" :: p :: rest => parseBuildArgs { opts with outPath := some ⟨p⟩ } rest
  | "--shared-input" :: p :: rest => parseBuildArgs { opts with sharedInputPath := some ⟨p⟩ } rest
  | "--input" :: p :: rest => parseBuildArgs { opts with sharedInputPath := some ⟨p⟩ } rest
  | "--root" :: r :: rest =>
      if r.isEmpty then .error "--root: symbol name must be non-empty"
      else parseBuildArgs { opts with rootName := r } rest
  | "--arity" :: v :: rest => do
      let n ← parseNatArg "--arity" v
      parseBuildArgs { opts with arity := n } rest
  | "--reduce" :: v :: rest => do
      let r ← parseReduce v
      parseBuildArgs { opts with reduce := r } rest
  | "--threads" :: v :: rest => do
      let n ← parseNatArg "--threads" v
      parseBuildArgs { opts with maxThreads := n } rest
  | "--max-threads" :: v :: rest => do
      let n ← parseNatArg "--max-threads" v
      parseBuildArgs { opts with maxThreads := n } rest
  | "--stack-mb" :: v :: rest => do
      let n ← parseNatArg "--stack-mb" v
      parseBuildArgs { opts with stackBytes := n * 2 ^ 20 } rest
  | "--stack" :: v :: rest => do
      let n ← parseNatArg "--stack" v
      parseBuildArgs { opts with stackBytes := n } rest
  | "--region-mb" :: v :: rest => do
      let n ← parseNatArg "--region-mb" v
      parseBuildArgs { opts with regionBytes := n * 2 ^ 20 } rest
  | "--region" :: v :: rest => do
      let n ← parseNatArg "--region" v
      parseBuildArgs { opts with regionBytes := n } rest
  | "--stats" :: rest => parseBuildArgs { opts with stats := true } rest
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown or incomplete option: {arg}"
      else if opts.objPath.isNone then
        parseBuildArgs { opts with objPath := some ⟨arg⟩ } rest
      else
        .error s!"unexpected positional argument: {arg}"

/-- Parse and validate CLI arguments for `ixcc thread-exe` / `ixcc --threads`. -/
def parseArgs (args : List String) : Except String ThreadOptions :=
  match args with
  | [] => .error "no arguments given"
  | ["-h"] | ["--help"] => .ok { command := .help }
  | "verify" :: rest => parseVerifyArgs none false rest
  | "build" :: rest => parseArgs rest
  | _ => do
      let opts ← parseBuildArgs {} args
      if opts.command == .help then
        return opts
      let some objPath := opts.objPath
        | throw "missing required --obj <worker.o>"
      let some outPath := opts.outPath
        | throw "missing required -o <out.elf>"
      if pathKey outPath == pathKey objPath then
        throw s!"{outPath} is both input (--obj) and output (-o)"
      if let some shPath := opts.sharedInputPath then
        if pathKey outPath == pathKey shPath then
          throw s!"{outPath} is both input (--shared-input) and output (-o)"
      if opts.maxThreads < 1 || opts.maxThreads > maxSupportedThreads then
        throw s!"--threads must be in 1..{maxSupportedThreads}, got {opts.maxThreads}"
      if opts.arity < 2 || opts.arity > 5 then
        throw s!"--arity must be in 2..5, got {opts.arity}"
      return opts

/-! ## Pure Certified Builder & Independent ELF64 Verifier -/

/-- Summary metadata returned by `buildThreadExe` after `ThreadShell.writeChecked` succeeds. -/
structure ThreadBuildResult where
  bytes : ByteArray
  rootSym : String
  arity : Nat
  reduce : ReduceOp
  layout : ThreadLayout
  sharedInputSize : Nat
  phdrCount : Nat
  rwSegmentCount : Nat
  textSize : Nat
  shellSize : Nat
  deriving Inhabited

/-- Summary returned by `verifyThreadExe` after independent multi-PHDR ELF inspection. -/
structure ThreadExeSummary where
  fileSize : Nat
  entryAddr : Nat
  phdrCount : Nat
  rwSegmentCount : Nat
  maxThreadsInferred : Nat
  hasRodata : Bool
  hasSharedInput : Bool
  sharedInputSize : Nat
  guardGapsVerified : Bool
  nonExecStack : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure certified builder wrapping a compiled IxCC `.o` into a standalone multi-core ELF64
executable via `ThreadShell.writeChecked`, with optional C2 frozen read-only shared input. -/
def buildThreadExe (object : ByteArray) (root : String) (arity : Nat)
    (reduce : ReduceOp := .sum) (layout : ThreadLayout := {})
    (sharedInput : Option ByteArray := none) : Except String ThreadBuildResult := do
  let rootSym := normalizeRoot root
  let input : ThreadInput := {
    object
    root := rootSym
    arity
    reduce
    layout
    sharedInput
  }
  let cert ← (ThreadShell.writeChecked input).mapError Error.render
  let p := cert.checked.plan.placement
  let hasShared := cert.checked.sharedPlan.isSome
  let phdrCount := threadProgramCount layout.segments.length p.hasRodata hasShared
  return {
    bytes := cert.checked.bytes
    rootSym
    arity
    reduce
    layout
    sharedInputSize := input.sharedInputSize
    phdrCount
    rwSegmentCount := layout.segments.length
    textSize := p.textSize
    shellSize := p.shellSize
  }

private def adjacentGapsAreGuard : List Read.ProgramHeader → Bool
  | [] | [_] => true
  | a :: b :: rest =>
      (a.address + a.memorySize + guardGap == b.address) && adjacentGapsAreGuard (b :: rest)

/-- Independent structural verification of an existing multi-thread ELF64 executable using
`parseMultiPhdr`: checks ELF64 x86-64 `ET_EXEC`, non-executable `PT_GNU_STACK`, separate RW
`PT_LOAD` segments separated by exact 4 KiB (`guardGap`) unmapped gaps, and strictly `PF_R`
(`flags = 4`, non-writable and non-executable) permissions on any C2 shared-input segment at
`sharedInputBase`. -/
def verifyThreadExe (bytes : ByteArray) : Except String ThreadExeSummary := do
  let some view := parseMultiPhdr bytes
    | throw "not a valid multi-PHDR ELF64 executable"
  unless view.header.objectType == 2 && view.header.machine == 62 do
    throw "expected x86-64 ET_EXEC ELF64 header"
  let rxLoads := view.programs.filter fun ph => ph.kind == 1 && ph.flags == 5
  unless rxLoads.length == 1 do
    throw s!"expected exactly 1 RX file PT_LOAD, found {rxLoads.length}"
  let rwLoads := view.programs.filter fun ph => ph.kind == 1 && ph.fileSize == 0
  unless 3 ≤ rwLoads.length && rwLoads.length % 2 == 1 do
    throw s!"invalid RW PT_LOAD segment count {rwLoads.length} (expected 1 + 2*maxThreads)"
  unless rwLoads.all (fun ph => ph.flags == 6 && ph.address % 0x1000 == 0 && ph.memorySize % 0x1000 == 0) do
    throw "RW PT_LOAD segments must be page-aligned PF_R|PF_W"
  unless adjacentGapsAreGuard rwLoads do
    throw "adjacent RW PT_LOAD segments do not maintain exact 4096-byte unmapped MMU guard gaps"
  let gnuStacks := view.programs.filter fun ph => ph.kind == 0x6474e551
  let nonExecStack := gnuStacks.length == 1 && gnuStacks.all (fun ph => (ph.flags &&& 1) == 0)
  unless nonExecStack do
    throw "missing or executable PT_GNU_STACK program header"
  let rodataLoads := view.programs.filter fun ph => ph.kind == 1 && ph.address == rodataBase
  unless rodataLoads.all (fun ph => ph.flags == 4) do
    throw ".rodata PT_LOAD must be strictly PF_R (flags = 4)"
  let sharedLoads := view.programs.filter fun ph => ph.kind == 1 && ph.address == sharedInputBase
  unless sharedLoads.length ≤ 1 do
    throw s!"duplicate shared-input PT_LOAD headers ({sharedLoads.length})"
  unless sharedLoads.all (fun ph => ph.flags == 4 && ph.fileSize == ph.memorySize && ph.offset % 0x1000 == 0 &&
      0 < ph.fileSize && ph.offset + ph.fileSize ≤ bytes.size &&
      sharedInputBase + alignUp ph.memorySize 0x1000 ≤ dataBase) do
    throw "C2 shared-input PT_LOAD failed strict PF_R / page-alignment / bounds check"
  let sharedInputSize := match sharedLoads.head? with
    | some ph => ph.fileSize
    | none => 0
  let maxThreadsInferred := (rwLoads.length - 1) / 2
  return {
    fileSize := bytes.size
    entryAddr := view.header.entry
    phdrCount := view.programs.length
    rwSegmentCount := rwLoads.length
    maxThreadsInferred
    hasRodata := !rodataLoads.isEmpty
    hasSharedInput := !sharedLoads.isEmpty
    sharedInputSize
    guardGapsVerified := true
    nonExecStack
  }

/-! ## Atomic File Commit & IO CLI Entrypoint -/

private def readBinFile (path : FilePath) : IO (Except String ByteArray) := do
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bs => return .ok bs
  | .error e => return .error s!"{path}: {e}"

private def writeExeAtomic (outPath : FilePath) (bytes : ByteArray) : IO (Except String Unit) := do
  let stamp ← IO.monoNanosNow
  let tmpPath : FilePath := ⟨s!"{outPath}.ixcc-tmp-{stamp}"⟩
  match ← (do
      IO.FS.writeBinFile tmpPath bytes
      IO.setAccessRights tmpPath { user := { read := true, write := true, execution := true } }
      IO.FS.rename tmpPath outPath).toBaseIO with
  | .ok () => return .ok ()
  | .error e =>
      let _ ← (IO.FS.removeFile tmpPath).toBaseIO
      return .error s!"{outPath}: {e}"

private def reduceName : ReduceOp → String
  | .sum => "sum"
  | .xor => "xor"

/-- Self-contained CLI entrypoint for `ixcc thread-exe` / `ixcc --threads`.
Returns exit codes aligned with `IxCC.Cli.Outcome` (`0` ok, `1` declined, `2` usage, `3` rejected). -/
def runThreadExe (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
      IO.eprintln s!"ixcc thread-exe: {msg}\n{usage}"
      return 2
  | .ok opts =>
      match opts.command with
      | .help =>
          IO.println usage
          return 0
      | .verify exePath =>
          match ← readBinFile exePath with
          | .error e =>
              IO.eprintln s!"ixcc thread-exe: {e}"
              return 2
          | .ok bytes =>
              match verifyThreadExe bytes with
              | .error why =>
                  IO.eprintln s!"ixcc thread-exe: verification rejected: {why}"
                  return 3
              | .ok summary =>
                  IO.println s!"thread-exe verified: {exePath} ({summary.fileSize} bytes, phdrs={summary.phdrCount}, rwSegments={summary.rwSegmentCount}, maxThreads={summary.maxThreadsInferred}, guardGaps4KiB={summary.guardGapsVerified}, sharedInput={summary.sharedInputSize}B)"
                  if opts.stats then
                    IO.println s!"  entry: 0x{String.ofList (Nat.toDigits 16 summary.entryAddr)}, rodata={summary.hasRodata}, sharedInputPF_R={summary.hasSharedInput}, nonExecStack={summary.nonExecStack}"
                  return 0
      | .build =>
          let some objPath := opts.objPath
            | IO.eprintln s!"ixcc thread-exe: missing --obj\n{usage}"
              return 2
          let some outPath := opts.outPath
            | IO.eprintln s!"ixcc thread-exe: missing -o\n{usage}"
              return 2
          let objBytes ← match ← readBinFile objPath with
            | .ok bs => pure bs
            | .error e =>
                IO.eprintln s!"ixcc thread-exe: {e}"
                return 2
          let sharedInput? ← match opts.sharedInputPath with
            | none => pure none
            | some shPath =>
                match ← readBinFile shPath with
                | .ok bs => pure (some bs)
                | .error e =>
                    IO.eprintln s!"ixcc thread-exe: {e}"
                    return 2
          let layout : ThreadLayout := {
            maxThreads := opts.maxThreads
            stack := opts.stackBytes
            region := opts.regionBytes
          }
          match buildThreadExe objBytes opts.rootName opts.arity opts.reduce layout sharedInput? with
          | .error why =>
              IO.eprintln s!"ixcc thread-exe: certification refused: {why}"
              return 1
          | .ok res =>
              match ← writeExeAtomic outPath res.bytes with
              | .error e =>
                  IO.eprintln s!"ixcc thread-exe: {e}"
                  return 2
              | .ok () =>
                  IO.println s!"thread-exe certified: {outPath} ({res.bytes.size} bytes, root={res.rootSym}, arity={res.arity}, reduce={reduceName res.reduce}, maxThreads={res.layout.maxThreads}, phdrs={res.phdrCount}, rwSegments={res.rwSegmentCount}, sharedInput={res.sharedInputSize}B, Shell.Valid=true)"
                  if opts.stats then
                    IO.println s!"  text={res.textSize}B, shell={res.shellSize}B, stack={res.layout.stack}B/thread, region={res.layout.region}B/thread, guardGaps=4096B"
                  return 0

/-- Dispatch alias accepting an optional leading `"thread-exe"` or `"--threads"` subcommand token,
enabling a 3-line hook in `IxCC/Cli.lean`. -/
def run (args : List String) : IO UInt32 :=
  match args with
  | "thread-exe" :: rest => runThreadExe rest
  | "threads" :: rest => runThreadExe rest
  | _ => runThreadExe args

end IxCC.Cli.Thread

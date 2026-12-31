import IxCC.X86.Exe.ThreadShell
import IxCC.Sys.Thread.Par

/-!
# Multi-Core ELF64 Shell CLI Handler (`IxCC.Cli.Thread`)

Self-contained CLI module for building and structurally checking standalone, zero-libc,
seccomp-confined multi-core Linux x86-64 shell executables (`IxCC.X86.Exe.ThreadShell`) with
optional C2 read-only shared input (`PF_R` at `sharedInputBase = 0x0200_0000_0000`, `1 TiB`
window) and hardware-enforced 4 KiB unmapped MMU guard pages.

**Scope (shell structure only):** `thread-exe` checks only `ThreadShell` ELF64 layout, PHDR,
W^X, and guard-gap invariants (`Shell.Valid`). It does **not** replay or verify `.ix.cert`
certificates or certify the worker `.o` payload's semantics.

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
- `0`: success (shell-valid executable written atomically, or ELF shell-structure check passed;
  worker payload is uncertified and no `.ix.cert` is checked)
- `1`: declined / shell build refused (`ThreadShell.writeChecked`)
- `2`: usage error (malformed flags, path clash, or unreadable input file)
- `3`: rejected (independent ELF shell-structure check of an existing binary failed)
-/

set_option autoImplicit false

namespace IxCC.Cli.Thread

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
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
    "  --shared-input FILE  map frozen read-only input ByteArray PF_R at 0x020000000000 (C2, 1 TiB window, zero-copy)",
    "  scope:               checks ELF64 shell/PHDR/guard-gap structure only (Shell.Valid); does NOT",
    "                       verify worker .o payload semantics or check any .ix.cert trailer (payload uncertified)",
    "  exit status: 0 success, 1 declined, 2 usage error, 3 shell-structure check rejected"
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

/-! ## Pure Shell Builder & Independent ELF64 Structural Checker -/

/-- Summary metadata returned by `buildThreadExe` after `ThreadShell.writeChecked` succeeds
(ELF shell structure valid; worker payload itself is uncertified). -/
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

/-- Pure shell builder wrapping a worker `.o` into a standalone multi-core ELF64 executable via
`ThreadShell.writeChecked` (checks ELF shell/PHDR/guard-gap invariants `Shell.Valid` only; does
not verify or certify the worker `.o` payload semantics), with optional C2 frozen read-only
shared input. -/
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

private def validElf64Ident (ident : ByteArray) : Bool :=
  ident.size == 16 &&
  ident[0]? == some 0x7f && ident[1]? == some 0x45 &&
  ident[2]? == some 0x4c && ident[3]? == some 0x46 &&
  ident[4]? == some 2 && ident[5]? == some 1 && ident[6]? == some 1

private def phdrsNonOverlapping : List Read.ProgramHeader → Bool
  | [] => true
  | a :: rest =>
      rest.all (fun b => a.address + a.memorySize ≤ b.address || b.address + b.memorySize ≤ a.address) &&
      phdrsNonOverlapping rest

private def verifySectionHeaders (bytes : ByteArray) (h : ELFRead.Header) : Except String Unit := do
  if h.sectionCount == 0 then
    unless h.sectionOffset == 0 && h.sectionNames == 0 do
      throw "e_shnum = 0 requires e_shoff = 0 and e_shstrndx = 0"
  else
    unless h.sectionEntrySize == 64 do
      throw s!"invalid e_shentsize {h.sectionEntrySize} (expected 64)"
    unless h.sectionNames < h.sectionCount do
      throw s!"e_shstrndx ({h.sectionNames}) out of bounds for e_shnum ({h.sectionCount})"
    unless h.sectionOffset + 64 * h.sectionCount ≤ bytes.size do
      throw "section header table extends past EOF"
    for i in List.range h.sectionCount do
      let some sh := ELFRead.sectionHeader bytes (h.sectionOffset + 64 * i)
        | throw s!"unreadable section header {i}"
      if sh.sectionType != 0 && sh.sectionType != 8 then
        unless sh.offset + sh.size ≤ bytes.size do
          throw s!"section {i} extends past EOF"
      -- Enforce W^X: reject any section marked both SHF_WRITE (1) and SHF_EXECINSTR (4).
      unless (sh.flags &&& 1 == 0) || (sh.flags &&& 4 == 0) do
        throw s!"section {i} violates W^X (both SHF_WRITE and SHF_EXECINSTR)"

/-- Independent structural check of an existing multi-thread ELF64 executable using
`parseMultiPhdr`: checks ELF64 ident/header fields, entry-point containment inside the RX file
segment past headers, section-header bounds and W^X, non-executable `PT_GNU_STACK`, `PT_NOTE`
bounds, strict `PT_LOAD` classification/flags/bounds/page-alignment/non-overlap (forbidding RWX
or unexpected extra `PT_LOAD`s), exact 4 KiB (`guardGap`) unmapped gaps between RW segments,
control-segment size sufficiency, and strictly `PF_R` (`flags = 4`) permissions on any C2
shared-input segment at `sharedInputBase`.

**Scope:** checks ELF64 shell/PHDR structural invariants ONLY; does **not** check any `.ix.cert`
trailer or verify the semantics of the RX payload. -/
def verifyThreadExe (bytes : ByteArray) : Except String ThreadExeSummary := do
  let some view := parseMultiPhdr bytes
    | throw "not a valid multi-PHDR ELF64 executable"
  let h := view.header
  unless validElf64Ident h.ident do
    throw "invalid ELF64 little-endian ident header"
  unless h.objectType == 2 && h.machine == 62 && h.version == 1 do
    throw "expected x86-64 ET_EXEC EV_CURRENT ELF64 header"
  unless h.headerSize == 64 && h.programOffset == 64 && h.programEntrySize == 56 &&
      h.programCount == view.programs.length && 0 < h.programCount do
    throw "malformed ELF64 header sizes or program-header table offset"
  let () ← verifySectionHeaders bytes h
  let ptLoads := view.programs.filter fun ph => ph.kind == 1
  unless ptLoads.all (fun ph =>
      (ph.flags == 4 || ph.flags == 5 || ph.flags == 6) &&
      ph.fileSize ≤ ph.memorySize &&
      ph.offset + ph.fileSize ≤ bytes.size &&
      0 < ph.memorySize &&
      ph.address + ph.memorySize ≤ 2 ^ 47 &&
      ph.alignment == 0x1000 &&
      (ph.address % 0x1000 == ph.offset % 0x1000)) do
    throw "PT_LOAD failed strict flags (no RWX), bounds, alignment, or page-congruence check"
  unless phdrsNonOverlapping ptLoads do
    throw "PT_LOAD segments overlap in virtual address space"
  let rxLoads := ptLoads.filter fun ph => ph.flags == 5
  let some rx := rxLoads.head?
    | throw "expected exactly 1 RX file PT_LOAD, found 0"
  unless rxLoads.length == 1 && rx.offset == 0 && rx.address == fileBase &&
      rx.fileSize == rx.memorySize && 64 + 56 * h.programCount ≤ rx.fileSize &&
      rx.fileSize ≤ bytes.size && fileBase + rx.fileSize ≤ rodataBase do
    throw s!"invalid RX file PT_LOAD (count={rxLoads.length})"
  unless rx.address + 64 + 56 * h.programCount ≤ h.entry &&
      h.entry < rx.address + rx.fileSize do
    throw "ELF entry point lies outside the executable code area of RX PT_LOAD"
  let rwLoads := ptLoads.filter fun ph => ph.flags == 6 && ph.fileSize == 0 && ph.offset == 0
  unless 3 ≤ rwLoads.length && rwLoads.length % 2 == 1 &&
      rwLoads.length ≤ 1 + 2 * maxSupportedThreads do
    throw s!"invalid RW PT_LOAD segment count {rwLoads.length} (expected 1 + 2*maxThreads)"
  unless rwLoads.all (fun ph =>
      ph.address ≥ ctrlBase && ph.address % 0x1000 == 0 && ph.memorySize % 0x1000 == 0) do
    throw "RW PT_LOAD segments must be page-aligned PF_R|PF_W at or above ctrlBase"
  unless adjacentGapsAreGuard rwLoads do
    throw "adjacent RW PT_LOAD segments do not maintain exact 4096-byte unmapped MMU guard gaps"
  let maxThreadsInferred := (rwLoads.length - 1) / 2
  let some ctrlSeg := rwLoads.head?
    | throw "missing RW control PT_LOAD segment"
  unless ctrlSeg.address == ctrlBase &&
      ctrlSeg.memorySize ≥ 64 + maxThreadsInferred * slotStride do
    throw "control PT_LOAD segment must start at ctrlBase and cover all thread slots"
  let rodataLoads := ptLoads.filter fun ph => ph.flags == 4 && ph.address == rodataBase
  unless rodataLoads.length ≤ 1 do
    throw s!"duplicate .rodata PT_LOAD headers ({rodataLoads.length})"
  unless rodataLoads.all (fun ph =>
      ph.fileSize == ph.memorySize && 0 < ph.fileSize && ph.offset % 0x1000 == 0 &&
      rx.fileSize ≤ ph.offset && ph.offset + ph.fileSize ≤ bytes.size &&
      rodataBase + alignUp ph.memorySize 0x1000 ≤ dataBase) do
    throw ".rodata PT_LOAD failed strict PF_R / page-alignment / bounds check"
  let sharedLoads := ptLoads.filter fun ph => ph.flags == 4 && ph.address == sharedInputBase
  unless sharedLoads.length ≤ 1 do
    throw s!"duplicate shared-input PT_LOAD headers ({sharedLoads.length})"
  unless sharedLoads.all (fun ph =>
      ph.fileSize == ph.memorySize && 0 < ph.fileSize && ph.offset % 0x1000 == 0 &&
      rx.fileSize ≤ ph.offset && ph.offset + ph.fileSize ≤ bytes.size &&
      sharedInputBase + alignUp ph.memorySize 0x1000 ≤ sharedInputEnd) do
    throw "C2 shared-input PT_LOAD failed strict PF_R / page-alignment / bounds check"
  unless ptLoads.length == rxLoads.length + rodataLoads.length + sharedLoads.length + rwLoads.length do
    throw "unexpected extra or unclassified PT_LOAD segment"
  let noteLoads := view.programs.filter fun ph => ph.kind == 4
  unless noteLoads.length ≤ 1 && noteLoads.all (fun ph =>
      ph.flags == 4 && ph.offset + ph.fileSize ≤ bytes.size && ph.fileSize == ph.memorySize) do
    throw "malformed PT_NOTE program header"
  let gnuStacks := view.programs.filter fun ph => ph.kind == 0x6474e551
  let nonExecStack := gnuStacks.length == 1 &&
    gnuStacks.all (fun ph => (ph.flags &&& 1) == 0 && ph.fileSize == 0 && ph.memorySize == 0)
  unless nonExecStack do
    throw "missing, non-empty, or executable PT_GNU_STACK program header"
  unless view.programs.length ==
      ptLoads.length + noteLoads.length + gnuStacks.length do
    throw "unexpected extra ELF program header kind"
  let sharedInputSize := match sharedLoads.head? with
    | some ph => ph.fileSize
    | none => 0
  if h.sectionCount == 0 then
    match sharedLoads.head? with
    | none =>
        unless bytes.size == rx.fileSize do
          throw "unexpected trailing bytes past RX PT_LOAD"
    | some sh =>
        unless sh.offset == alignUp rx.fileSize 0x1000 && bytes.size == sh.offset + sh.fileSize do
          throw "unexpected layout or trailing bytes past C2 shared-input PT_LOAD"
  return {
    fileSize := bytes.size
    entryAddr := h.entry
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
                  IO.eprintln s!"ixcc thread-exe: shell-structure check rejected: {why}"
                  return 3
              | .ok summary =>
                  IO.println s!"thread-exe shell-structure ok (UNVERIFIED PAYLOAD: no .ix.cert checked): {exePath} ({summary.fileSize} bytes, phdrs={summary.phdrCount}, rwSegments={summary.rwSegmentCount}, maxThreads={summary.maxThreadsInferred}, guardGaps4KiB={summary.guardGapsVerified}, sharedInput={summary.sharedInputSize}B)"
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
              IO.eprintln s!"ixcc thread-exe: shell build refused: {why}"
              return 1
          | .ok res =>
              match ← writeExeAtomic outPath res.bytes with
              | .error e =>
                  IO.eprintln s!"ixcc thread-exe: {e}"
                  return 2
              | .ok () =>
                  IO.println s!"thread-exe shell-valid: {outPath} ({res.bytes.size} bytes, root={res.rootSym}, arity={res.arity}, reduce={reduceName res.reduce}, maxThreads={res.layout.maxThreads}, phdrs={res.phdrCount}, rwSegments={res.rwSegmentCount}, sharedInput={res.sharedInputSize}B, Shell.Valid=true (payload uncertified))"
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

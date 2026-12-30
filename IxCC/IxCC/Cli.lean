import IxCC.Recheck
import IxCC.Src.AutoHints
import IxCC.Exe
import IxCC.Exe.Isa
import IxCC.Recheck.NatCells
import IxCC.Incremental.NatCellsCached
import IxCC.Recheck.Rc.CellsProduce
import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.Recheck.Rc.CellsStreamReplay
import IxCC.Compile.CellsDirect
import IxCC.Recheck.Codec.CellsCertFile
import IxCC.Exe.Cert.CellsCheck
import IxCC.Exe.Cert.CellsGrounded
import IxCC.Cli.Thread
import IxCC.Recheck.Rc.CellsAsserts
import IxCC.X86.FuelSafepoint
import IxCC.X86.ExternBlob
import IxCC.X86.ExternStep
import IxCC.X86.IxMP.CertBlobs
import IxCC.Xv.ExternLower
import IxCK.Host.Limits

/-! # The `ixcc` command line

```text
ixcc compile CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... -o OUT.o
    [--rc auto|on] [--no-opt] [--grounded|--certified|--replay-only|--uncertified]
    [--isa base|modern|avx512] [--cert FILE] [--emit-cert FILE]
    [--dump-ir natcells] [--stats]
    [--exe FILE [--no-embed-cert] [--stdin] [--stack BYTES] [--region BYTES]]
ixcc check-cert CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... --cert FILE
    [--stdin] [--isa base|modern|avx512] [-o OUT.o] [--stats]
ixcc verify-exe FILE [--closure CLOSURE.ixe] [--root NAME|ADDR|NAME=ADDR]...
    [--cert FILE] [--grounded|--certified|--replay-only|--uncertified]
    [--stack BYTES] [--region BYTES] [--expect-target ADDR] [--expect-env ADDR]
    [--isa base|modern|avx512] [--stats]
```

**Backend.** `ixcc` targets the single trap-free arbitrary-precision counted-cells backend:
`Nat` values below `2^63` are tagged immediates and larger `Nat` values are represented as
counted leaf cells, with slow paths calling the closure's proved `Nat` library (`Recheck.NatLib`).
`--nat-cells` is accepted as an idempotent no-op alias. Certified validated LIR SSA optimization
is enabled by default (`opt = true`); pass `--no-opt` for an unoptimized baseline build.

**Certification levels.**
- `--grounded` / `--certified` (default): for `--exe`, embeds a self-contained `.ix.cert` v3
  trailer and self-verifies it (replay, shape, kernel-meaning grounding, and trap-freedom) before
  writing; for `-o`, runs the grounded direct-object gates (`Compile.CellsDirect`).
- `--replay-only` / `--uncertified`: replay-only verification (or fast uncertified staging when
  no certificate, trailer, or `--stdin` is requested with `opt = true`).

**Exit statuses** (`Outcome`):
- `0`: success
- `1`: declined (program outside the accepted fragment, or assertion failure)
- `2`: usage error (malformed command line, or unreadable/unwritable path)
- `3`: rejected (certificate, executable, or claim check failed)
- `4`: internal error
- `6`: declined by a kernel limit -/

namespace IxCC.Cli

open System IxCC.Recheck

/-- Core CLI subcommands handled by `parse` and `dispatchPlan`. -/
inductive Command where
  | compile
  | checkCert
  | verifyExe
  deriving DecidableEq, Repr, Inhabited

namespace Command

def ofString? : String → Option Command
  | "compile" => some .compile
  | "check-cert" => some .checkCert
  | "verify-exe" => some .verifyExe
  | _ => none

def name : Command → String
  | .compile => "compile"
  | .checkCert => "check-cert"
  | .verifyExe => "verify-exe"

end Command

/-- Reference-counting compilation mode (`--rc auto|on`). -/
inductive RcMode where
  | on
  | auto
  deriving DecidableEq, Repr, Inhabited

namespace RcMode

def parse : String → Option RcMode
  | "on" => some .on
  | "auto" => some .auto
  | _ => none

end RcMode

structure Options where
  command : String := ""
  closure : Option FilePath := none
  roots : List String := []
  out : Option FilePath := none
  cert : Option FilePath := none
  emitCert : Option FilePath := none
  signatures : Option FilePath := none
  dumps : List String := []
  stats : Bool := false
  ixon : Bool := false
  rc : RcMode := .auto
  rcExplicit : Bool := false
  opt : Bool := true
  optExplicit : Bool := false
  expectTarget : Option Ixon.Address := none
  expectEnv : Option Ixon.Address := none
  exe : Option FilePath := none
  embedCert : Bool := false
  noEmbedCert : Bool := false
  verifyExe : Option FilePath := none
  layout : X86.Exe.Layout := {}
  layoutGiven : Bool := false
  stdin : Bool := false
  stream : Bool := false
  packedExports : Bool := false
  maxInput : Option Nat := none
  certLevel : X86.Exe.Cert.CertLevel := .grounded
  certLevelExplicit : Bool := false
  isa : Option Xv.Select.IsaTarget := none
  externFfi : List FilePath := []
  unsafeUnverifiedExternFfi : Bool := false
  ixosFuel : Bool := false
  ixosSlab : Bool := false
  cacheDir : Option FilePath := none
  noCache : Bool := false
  kernel : List (Ix.Kernel.Host.Setting × String) := []
  deriving Inhabited

def usage : String :=
  "\n".intercalate [
    "usage:",
    "  ixcc compile CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... -o OUT.o",
    "      [--rc auto|on] [--no-opt] [--certified|--grounded|--uncertified|--replay-only]",
    "      [--isa base|modern|avx512] [--extern-ffi FILE.ixffi]... [--cert FILE] [--emit-cert FILE]",
    "      [--cache-dir DIR | --no-cache] [--dump-ir natcells] [--stats]",
    "      [--exe FILE [--no-embed-cert] [--stdin] [--stack BYTES] [--region BYTES]]",
    "  ixcc check-cert CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... --cert FILE",
    "      [--stdin] [--isa base|modern|avx512] [--extern-ffi FILE.ixffi]... [-o OUT.o] [--stats]",
    "  ixcc verify-exe FILE [--closure CLOSURE.ixe] [--root NAME|ADDR|NAME=ADDR]...",
    "      [--cert FILE] [--certified|--grounded|--uncertified|--replay-only]",
    "      [--stack BYTES] [--region BYTES] [--expect-target ADDR] [--expect-env ADDR]",
    "      [--isa base|modern|avx512] [--extern-ffi FILE.ixffi]... [--stats] [--ixon]",
    "backend: trap-free arbitrary-precision counted-cells (--nat-cells is an idempotent alias);",
    "      certified validated LIR SSA optimization is enabled by default (--no-opt to disable).",
    "certification levels (compile and verify-exe; recorded in .ix.cert trailers):",
    "  --certified / --grounded (default): replay + shape + kernel-meaning grounding and",
    "      trap-freedom; --exe embeds a self-contained Mode 0x03 .ix.cert trailer and",
    "      self-verifies it; -o runs the grounded direct-object gates (not Tier1/Tier2).",
    "  --uncertified / --replay-only: replay-only verification (or fast uncertified staging when",
    "      no certificate, trailer, or --stdin is requested with optimization enabled).",
    "  check-cert is replay-only (skips grounding, checkSeedClosure, checkCanonicalRelevance,",
    "      and NatLib gates); use verify-exe FILE --expect-target ADDR --expect-env ADDR.",
    "--isa base|modern|avx512 selects x86_64-base (default), x86_64-modern, or x86_64-avx512;",
    "      --isa base/modern emit Mode 0x03 .ix.cert trailers (pinned legacy format);",
    "      --isa avx512 --exe embeds a Mode 0x04 .ix.cert trailer carrying IsaTarget + feature mask.",
    "--extern-ffi FILE.ixffi accepts .ixffi blobs matching one of the 16 Lean-proved built-in",
    "      CertBlobs; standalone ixcc rejects arbitrary external .ixffi STARK proofs fail-closed",
    "      (RC=3, extern.ffi.unverified_stark) — verify arbitrary external .ixffi STARK proofs",
    "      via IxCCArgument.AccFfi.verifyAccFfiProduction (dev-only non-grounded opt-in:",
    "      --unsafe-unverified-extern-ffi with --replay-only and --no-embed-cert; refused by",
    "      --grounded and verify-exe).",
    "  ixcc thread-exe --obj WORKER.o -o OUT.elf [--root NAME] [--arity 2..5] [--reduce sum|xor]",
    "      [--threads 1..64] [--stack BYTES] [--region BYTES] [--shared-input FILE]",
    "  ixcc thread-exe verify OUT.elf [--stats]",
    "  --dump-ir natcells prints the cells layout diagnostics.",
    "incremental cache (producer-only on compile; strictly refused on verify-exe, check-cert, and --cert):",
    "  --cache-dir DIR enables HMAC-B2M16 authenticated content-addressed per-function caching",
    "      (bit-identical .o; key via IXCC_CACHE_KEY or auto-created 0600 DIR/.ixcc-cache.key;",
    "      validates every hit with checkFuncWithPlan / Validate.func / FrameLayout.check;",
    "      refused on --stream and --stdin; certified compile --opt caches per-function back-end",
    "      Select/Alloc/Stacking while Lir.Opt.runTraced runs uncached to emit the replay trace;",
    "      for uncertified --replay-only builds, DIR is part of the producer trust boundary);",
    "  --no-cache disables disk caching explicitly (default when --cache-dir is omitted).",
    "outputs (-o, --exe, --emit-cert) are written together once everything is computed;",
    "      a failed run writes none and leaves pre-existing files untouched.",
    "kernel limits: --max-records N --max-blobs N --max-total-bytes N --max-record-bytes N",
    "      --max-record-univ-nodes N --max-depth N --workers N --level-budget N",
    "      (else IX_KERNEL_MAX_RECORDS, ..., IX_KERNEL_LEVEL_BUDGET); a decline by one exits 6.",
    "exit status: 0 success, 1 declined, 2 usage error, 3 rejected, 4 internal error,",
    "      6 declined by a kernel limit.",
    "IXCC_REEXEC=0: do not re-run on a larger stack (the caller sets LEAN_STACK_SIZE_KB)"]

/-- The certification level a run enforces: the explicit flag when given, else `.grounded`. -/
def Options.effectiveCertLevel (o : Options) : X86.Exe.Cert.CertLevel :=
  if o.certLevelExplicit then o.certLevel else .grounded

def setCertLevel (o : Options) (lvl : X86.Exe.Cert.CertLevel) : Except String Options :=
  if o.certLevelExplicit && o.certLevel != lvl then
    throw s!"conflicting certification level flags ({o.certLevel.render} vs {lvl.render})"
  else
    pure { o with certLevel := lvl, certLevelExplicit := true }

def parseRest (o : Options) : List String → Except String Options
  | [] =>
    pure { o with roots := o.roots.reverse, dumps := o.dumps.reverse,
                  kernel := o.kernel.reverse, externFfi := o.externFfi.reverse }
  | "--closure" :: f :: rest => parseRest { o with closure := some f } rest
  | "--root" :: n :: rest => parseRest { o with roots := n :: o.roots } rest
  | "-o" :: f :: rest => parseRest { o with out := some f } rest
  | "--rc" :: m :: rest =>
    match RcMode.parse m with
    | some mode => parseRest { o with rc := mode, rcExplicit := true } rest
    | none =>
      if m == "off" then
        throw "--rc off has been removed on the unified counted-cells backend (use --rc auto or --rc on)"
      else throw s!"unknown --rc mode {m}"
  | "--opt" :: rest => parseRest { o with opt := true, optExplicit := true } rest
  | "--no-opt" :: rest => parseRest { o with opt := false, optExplicit := true } rest
  | "--certified" :: rest => setCertLevel o .grounded >>= (parseRest · rest)
  | "--grounded" :: rest => setCertLevel o .grounded >>= (parseRest · rest)
  | "--shape-only" :: _ | "--strict-shape" :: _ =>
    throw "shape-only mode has been removed; use --grounded or --replay-only"
  | "--uncertified" :: rest => setCertLevel o .replayOnly >>= (parseRest · rest)
  | "--replay-only" :: rest => setCertLevel o .replayOnly >>= (parseRest · rest)
  | "--nat-cells" :: rest => parseRest o rest
  | "--expect-target" :: a :: rest =>
    match Ixon.Address.fromString a with
    | some t => parseRest { o with expectTarget := some t } rest
    | none => throw s!"--expect-target takes an address of 64 hexadecimal digits, not {a}"
  | "--expect-env" :: a :: rest =>
    match Ixon.Address.fromString a with
    | some e => parseRest { o with expectEnv := some e } rest
    | none => throw s!"--expect-env takes an address of 64 hexadecimal digits, not {a}"
  | "--cert" :: f :: rest => parseRest { o with cert := some f } rest
  | "--emit-cert" :: f :: rest => parseRest { o with emitCert := some f } rest
  | "--signatures" :: f :: rest => parseRest { o with signatures := some f } rest
  | "--dump-ir" :: l :: rest =>
    if l == "natcells" then parseRest { o with dumps := l :: o.dumps } rest
    else throw s!"unknown IR level {l} (supported: natcells)"
  | "--stats" :: rest => parseRest { o with stats := true } rest
  | "--cache-dir" :: d :: rest => parseRest { o with cacheDir := some d } rest
  | "--no-cache" :: rest => parseRest { o with noCache := true } rest
  | "--ixos-fuel" :: rest => parseRest { o with ixosFuel := true } rest
  | "--ixos-slab" :: rest => parseRest { o with ixosSlab := true } rest
  | "--ixos" :: rest => parseRest { o with ixosFuel := true, ixosSlab := true } rest
  | "--ixon" :: rest => parseRest { o with ixon := true } rest
  | "--max-records" :: v :: rest => parseRest { o with kernel := (.maxRecords, v) :: o.kernel } rest
  | "--max-blobs" :: v :: rest => parseRest { o with kernel := (.maxBlobs, v) :: o.kernel } rest
  | "--max-total-bytes" :: v :: rest => parseRest { o with kernel := (.maxTotalBytes, v) :: o.kernel } rest
  | "--max-record-bytes" :: v :: rest => parseRest { o with kernel := (.maxRecordBytes, v) :: o.kernel } rest
  | "--max-record-univ-nodes" :: v :: rest =>
    parseRest { o with kernel := (.maxRecordUnivNodes, v) :: o.kernel } rest
  | "--max-depth" :: v :: rest => parseRest { o with kernel := (.maxDepth, v) :: o.kernel } rest
  | "--workers" :: v :: rest => parseRest { o with kernel := (.workers, v) :: o.kernel } rest
  | "--level-budget" :: v :: rest => parseRest { o with kernel := (.levelBudget, v) :: o.kernel } rest
  | "--exe" :: f :: rest => parseRest { o with exe := some f } rest
  | "--embed-cert" :: rest => parseRest { o with embedCert := true } rest
  | "--no-embed-cert" :: rest => parseRest { o with noEmbedCert := true } rest
  | "--cert-mode" :: _ =>
    throw "--cert-mode has been removed; ixcc emits grounded counted-cells .ix.cert executables only"
  | "--machine" :: _ =>
    throw "--machine has been removed"
  | "--stdin" :: rest => parseRest { o with stdin := true } rest
  | "--stream" :: rest => parseRest { o with stream := true } rest
  | "--packed-exports" :: rest => parseRest { o with packedExports := true } rest
  | "--max-input" :: n :: rest =>
    match n.toNat? with
    | some b => parseRest { o with maxInput := some b } rest
    | none => throw s!"--max-input takes a number of bytes, not {n}"
  | "--isa" :: t :: rest =>
    match t with
    | "base" => parseRest { o with isa := some .base } rest
    | "modern" => parseRest { o with isa := some .modern } rest
    | "avx512" => parseRest { o with isa := some .avx512 } rest
    | _ => throw s!"--isa takes base, modern, or avx512, not {t}"
  | "--extern-ffi" :: f :: rest =>
    parseRest { o with externFfi := f :: o.externFfi } rest
  | "--unsafe-unverified-extern-ffi" :: rest =>
    parseRest { o with unsafeUnverifiedExternFfi := true } rest
  | "--stack" :: n :: rest =>
    match n.toNat? with
    | some b => parseRest { o with layout := { o.layout with stack := b }, layoutGiven := true } rest
    | none => throw s!"--stack takes a number of bytes, not {n}"
  | "--region" :: n :: rest =>
    match n.toNat? with
    | some b => parseRest { o with layout := { o.layout with region := b }, layoutGiven := true } rest
    | none => throw s!"--region takes a number of bytes, not {n}"
  | arg :: rest =>
    if arg.startsWith "-" then throw s!"unknown option {arg}"
    else if o.command == "verify-exe" then
      if o.verifyExe.isSome then throw s!"unexpected argument {arg}"
      else parseRest { o with verifyExe := some arg } rest
    else if o.closure.isSome then throw s!"unexpected argument {arg}"
    else parseRest { o with closure := some arg } rest

/-- The files a run writes (`-o`, `--exe`, `--emit-cert`, `--signatures`), as given. -/
def Options.outputs (o : Options) : List FilePath :=
  [o.out, o.exe, o.emitCert, o.signatures].filterMap id

/-- The files a run reads, as given. -/
def Options.inputs (o : Options) : List FilePath :=
  [o.closure, o.cert].filterMap id ++ o.externFfi

/-- A path as written, without its `.` components and repeated separators. -/
def pathKey (f : FilePath) : String :=
  let parts := (f.toString.splitOn "/").filter fun c => c != "." && c != ""
  (if f.toString.startsWith "/" then "/" else "") ++ "/".intercalate parts

/-- Two outputs naming one file, or an output naming an input. -/
def outputClash (o : Options) : Option String :=
  let outs := o.outputs
  match outs.find? fun f => (outs.filter (pathKey · == pathKey f)).length > 1 with
  | some f => some s!"{f} is named by two outputs"
  | none =>
    match outs.find? fun f => o.inputs.any (pathKey · == pathKey f) with
    | some f => some s!"{f} is both an input and an output"
    | none => none

/-- Shared validation for `compile` and `check-cert` options. -/
def validateClosureOptions (cmd : Command) (o : Options) : Except String Options := do
  if o.closure.isNone then throw "no closure given"
  if cmd == .checkCert && o.exe.isSome then
    throw "check-cert does not read or write executables. Use verify-exe FILE --expect-target ADDR --expect-env ADDR"
  if cmd == .compile && o.out.isNone && o.exe.isNone then throw "no -o or --exe output given"
  if o.layoutGiven && o.exe.isNone then throw "--stack and --region apply to --exe"
  if o.stdin && o.stream then throw "cannot combine --stdin with --stream"
  if o.maxInput.isSome && !o.stream then throw "--max-input applies only to --stream"
  if o.stdin && cmd != .checkCert && o.exe.isNone then throw "--stdin applies to --exe (or check-cert)"
  if o.stream && cmd != .checkCert && o.exe.isNone && o.out.isNone then
    throw "--stream applies to --exe, -o, or check-cert"
  if o.embedCert && o.noEmbedCert then throw "cannot combine --embed-cert with --no-embed-cert"
  if (o.embedCert || o.noEmbedCert) && (cmd != .compile || o.exe.isNone) then
    throw "--embed-cert and --no-embed-cert apply to compile --exe"
  if o.stream && o.embedCert then
    throw "--stream does not yet support --embed-cert (.ix.cert trailer)"
  let o := { o with embedCert := cmd == .compile && o.exe.isSome && !o.noEmbedCert && !o.stream }
  if o.optExplicit && cmd == .checkCert then throw "--opt and --no-opt apply only to compile"
  if o.optExplicit && o.cert.isSome then throw "cannot combine --opt/--no-opt with --cert"
  if o.certLevelExplicit && cmd == .checkCert then
    throw "--certified, --grounded, --replay-only, and --uncertified apply to compile and verify-exe"
  let lvl := o.effectiveCertLevel
  if cmd == .compile then
    if o.stream && lvl == .grounded then
      throw "--stream does not yet support --grounded / .ix.cert trailers \
        (pass --replay-only for a certified stream replay executable, or omit --stream for a grounded executable)"
    if lvl == .grounded && o.exe.isSome && !o.embedCert then
      throw "grounded executables require --embed-cert (.ix.cert trailer; \
        pass --replay-only for a bare executable)"
  if o.packedExports then
    if cmd != .compile then
      throw "--packed-exports applies only to compile"
    if lvl != .replayOnly then
      throw "--packed-exports requires --uncertified (or --replay-only); certified/grounded \
        routes do not support packed multi-root export boundaries"
    if o.stream then
      throw "cannot combine --packed-exports with --stream"
    if o.stdin then
      throw "cannot combine --packed-exports with --stdin"
    if !o.opt then
      throw "--packed-exports requires --opt (incompatible with --no-opt)"
    if o.cert.isSome || o.emitCert.isSome then
      throw "cannot combine --packed-exports with --cert or --emit-cert"
    if o.exe.isSome && !o.noEmbedCert then
      throw "--packed-exports with --exe requires --no-embed-cert"
  if o.unsafeUnverifiedExternFfi then
    if cmd != .compile then
      throw "--unsafe-unverified-extern-ffi applies only to uncertified compile"
    if lvl == .grounded then
      throw "--unsafe-unverified-extern-ffi is refused under --grounded/--certified \
        (pass --replay-only/--uncertified and --no-embed-cert if using --exe); verify arbitrary \
        external .ixffi STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction"
    if o.exe.isSome && o.embedCert then
      throw "--unsafe-unverified-extern-ffi cannot emit an embedded .ix.cert trailer \
        (pass --no-embed-cert)"
  if o.expectTarget.isSome || o.expectEnv.isSome then
    throw "--expect-target and --expect-env apply to verify-exe"
  if (o.ixosFuel || o.ixosSlab) && (cmd != .compile || o.out.isNone) then
    throw "--ixos-fuel/--ixos-slab/--ixos apply only to compile -o OUT.o"
  if o.cert.isSome && o.rcExplicit then throw "cannot combine --rc with --cert"
  if cmd == .checkCert && (o.cacheDir.isSome || o.noCache) then
    throw "--cache-dir and --no-cache are refused by check-cert (verification never reads any disk cache)"
  if o.cacheDir.isSome && o.noCache then
    throw "cannot combine --cache-dir with --no-cache"
  if (o.cacheDir.isSome || o.noCache) && o.cert.isSome then
    throw "cannot combine --cache-dir or --no-cache with --cert (certificate replay never reads any disk cache)"
  if o.cacheDir.isSome && o.stream then
    throw "--cache-dir is not supported with --stream (omit --cache-dir or pass --no-cache)"
  if o.cacheDir.isSome && o.stdin then
    throw "--cache-dir is not supported with --stdin (omit --cache-dir or pass --no-cache)"
  if cmd == .checkCert && o.cert.isNone then throw "check-cert needs --cert"
  if let some why := outputClash o then throw why
  pure o

/-- Validation for `verify-exe` options. -/
def validateVerifyExeOptions (o : Options) : Except String Options := do
  if o.verifyExe.isNone then throw "no executable given"
  if o.cert.isSome && o.effectiveCertLevel == .grounded then
    throw "verify-exe --cert verifies a replay-only executable (pass --replay-only)"
  if o.cert.isSome && o.closure.isNone then
    throw "verify-exe --cert requires --closure FILE"
  if o.cert.isSome && (o.expectTarget.isSome || o.expectEnv.isSome) then
    throw "--expect-target and --expect-env apply only to grounded .ix.cert \
      executables (omit --cert)"
  if o.unsafeUnverifiedExternFfi then
    throw "--unsafe-unverified-extern-ffi is refused by verify-exe; verify arbitrary external \
      .ixffi STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction"
  if o.cacheDir.isSome || o.noCache then
    throw "--cache-dir and --no-cache are refused by verify-exe (verification never reads any disk cache)"
  if o.out.isSome || o.exe.isSome || o.emitCert.isSome || o.signatures.isSome ||
      !o.dumps.isEmpty || o.rcExplicit || o.optExplicit || o.ixosFuel || o.ixosSlab ||
      o.stdin || o.stream || o.packedExports || o.maxInput.isSome || o.embedCert || o.noEmbedCert then
    throw "verify-exe accepts only FILE [--closure FILE] \
      [--root ...]... [--cert FILE] [--stack BYTES] [--region BYTES] [--isa base|modern|avx512] \
      [--grounded|--replay-only] [--expect-target ADDR] [--expect-env ADDR] [--stats] \
      and kernel limits"
  pure o

def parse : List String → Except String Options
  | cmd :: rest =>
    match Command.ofString? cmd with
    | some .compile => parseRest { command := cmd } rest >>= validateClosureOptions .compile
    | some .checkCert => parseRest { command := cmd } rest >>= validateClosureOptions .checkCert
    | some .verifyExe => parseRest { command := cmd } rest >>= validateVerifyExeOptions
    | none => throw s!"unknown command {cmd}"
  | [] => throw "no command"

/-! ## Helpers -/

def cliErr (code message : String) : Err := { stage := .cli, code, message }

def readBin (f : FilePath) : ExceptT Err IO ByteArray := do
  (IO.FS.readBinFile f).toBaseIO >>= fun
    | .ok b => pure b
    | .error e => throw (cliErr "cli.read" s!"{f}: {e}")

/-- Retry `attempt` without the middle end's inline round when `retryInline` is enabled. -/
def withRetry {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] {α : Type} (cfg : Config)
    (attempt : Config → m α) : m α :=
  if cfg.budgets.retryInline then
    tryCatch (attempt cfg) fun e => tryCatch (attempt cfg.noRetry) fun _ => throw e
  else attempt cfg

def timed {ε α : Type} (action : ExceptT ε IO α) : ExceptT ε IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← action
  return (r, (← IO.monoMsNow) - t0)

/-- A pure stage, evaluated when the action runs (so `timed` measures it). -/
def lift {α : Type} (x : Unit → Except Err α) : ExceptT Err IO α := ExceptT.mk (IO.lazyPure x)

/-- Auto-discovered ingress: decodes the envelope, resolves `--root`, runs the certified kernel's
acceptance and N5 mode check, discovers `.eqn`/`.word` proposals from theorem statements, and
builds `Recheck.Input` plus encoded hints bytes when requested. -/
def ingressAuto (bytes : ByteArray) (roots : List String)
    (limits : Ix.Kernel.Admission.Limits) (needEqBytes : Bool)
    (traceStages : Bool := false) :
    ExceptT Err IO (Input × Nat × Nat × ByteArray) := do
  let logSub (lbl : String) (ms : Nat) (extra : String := "") : ExceptT Err IO Unit := do
    if traceStages then
      let sfx := if extra.isEmpty then "" else s!" ({extra})"
      IO.eprintln s!"[stage] ing.{lbl}: {ms} ms{sfx}"
      (← IO.getStderr).flush
  let (env, tDec) ← timed <| lift fun _ =>
    (decodeEnvAt bytes limits).mapError fun m =>
      { stage := .ingress, code := "decode", message := m }
  logSub "decode" tDec s!"consts={env.consts.size}"
  let (chosen, tRoots) ← timed <| lift fun _ =>
    (Src.AutoHints.resolveRoots env roots).mapError fun m =>
      { stage := .cli, code := "cli.root", message := m }
  logSub "roots" tRoots
  let (acc, tAcc) ← timed <| lift fun _ =>
    (Src.KernelFront.accept env limits).mapError fun r =>
      { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  logSub "accept" tAcc
  let pins := Src.KernelFront.pinsOfTable acc.table
  let (proposals, tAutoMs) ← timed (lift fun _ => .ok (Src.AutoHints.discover env pins))
  logSub "autoHints" tAutoMs s!"props={proposals.size}"
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : Src.Hints := { roots := namedRoots, proposals }
  let (records, tReach) ← timed <| lift fun _ =>
    (Src.Ingress.reachPar env (Src.Ingress.Seeds.of hints pins)).mapError fun m =>
      { stage := .ingress, code := "decode", message := m }
  logSub "reach" tReach s!"recs={records.size}"
  let (_, tMode) ← timed <| lift fun _ =>
    (Src.KernelFront.defaultModeCheck { acc with eqns := modeCheckEqns hints }).mapError fun r =>
      { stage := .ingress, code := "mode-check", message := r.report }
  logSub "modeCheck" tMode
  let (p, tRead) ← timed <| lift fun _ =>
    (Src.Ingress.readConstsPar env records (namedRoots.map (·.1))).mapError fun m =>
      { stage := .ingress, code := "ingress", message := m }
  logSub "readConsts" tRead s!"consts={p.size}"
  let (p, tKnown) ← timed <| lift fun _ =>
    let p1 := { p with known := { pins } }
    .ok { p1 with known := Src.Pinned.known p1 }
  logSub "known" tKnown
  let (rd, tRd) ← timed <| lift fun _ =>
    (Src.KernelFront.Reading.build acc p).mapError fun m =>
      { stage := .ingress, code := "faithful", message := m }
  logSub "reading" tRd
  let inp : Input := { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }
  let eqBytes := if needEqBytes then hints.encode else ByteArray.empty
  pure (inp, proposals.size, tAutoMs, eqBytes)

/-- Short CLI flag name for each published x86-64 profile. -/
def isaName : Xv.Select.IsaTarget → String
  | .base => "base"
  | .modern => "modern"
  | .avx512 => "avx512"

/-- The tier the replayed program needs (`Exe.Cert.requiredIsaOf`). -/
def requiresLine (p : X86.Program) : String :=
  s!"requires: {(Exe.Cert.requiredIsaOf p).render}"

/-- The claim `--embed-cert` binds, as printed. -/
def claimLine (c : CompileClaim) : String :=
  s!"executable certificate verified: target {c.target}, policy {repr c.policy}, \
    environment root {c.env}"

/-- Format the verified ABI of an executable in its verified tag order. -/
def abiLines (abi : IxCC.Correct.Abi) : Array String := Id.run do
  let conv := match abi.convention with
    | .argvDecimal => "decimal argv"
    | .stdinBytes _ => "stdin bytes (ByteArray)"
  let kinds := abi.params.map fun p => match p with
    | .nat => "Nat"
    | .erased _ => "erased"
  let mut lines := #[s!"ABI: {conv}, parameters [{String.intercalate ", " kinds}]"]
  match abi.result with
  | .nat => lines := lines.push "result: decimal Nat"
  | .word bits addr => lines := lines.push s!"result: unsigned {bits}-bit word, ofNat {addr}"
  | .data ty => lines := lines.push s!"result: data {repr ty}"
  | .enum ctors =>
    lines := lines.push "result: enum (kernel constructor addresses)"
    for (addr, tag) in ctors.zipIdx do
      lines := lines.push s!"  #{tag} = {addr}"
  return lines

/-! ## Outcomes and exit statuses -/

inductive Outcome where
  | declined
  | usage
  | rejected
  | internal
  deriving DecidableEq, Repr, Inhabited

def Outcome.exitCode : Outcome → UInt32
  | .declined => 1
  | .usage => 2
  | .rejected => 3
  | .internal => 4

structure Failure where
  outcome : Outcome
  err : Err
  deriving Inhabited

def classify (k : Outcome) (e : Err) : Outcome :=
  if e.code.startsWith "cli." then .usage
  else if e.code == "rt.internal" then .internal
  else if e.code.startsWith "assert." then .declined
  else k

def phase {α : Type} (k : Outcome) (x : ExceptT Err IO α) : ExceptT Failure IO α :=
  ExceptT.adapt (fun e => { outcome := classify k e, err := e }) x

def failure {α : Type} (k : Outcome) (e : Err) : ExceptT Failure IO α :=
  throw { outcome := k, err := e }

/-! ## Outputs, all or nothing -/

structure Output where
  path : FilePath
  bytes : ByteArray
  executable : Bool := false

def removeFileIfAny (f : FilePath) : IO Unit := do
  match ← f.symlinkMetadata.toBaseIO with
  | .ok m =>
    if m.type == .file || m.type == .symlink then
      try IO.FS.removeFile f catch _ => pure ()
  | .error _ => pure ()

def existingOutputs (o : Options) : IO (List FilePath) := do
  let mut found : List FilePath := []
  for f in o.outputs do
    match ← f.symlinkMetadata.toBaseIO with
    | .ok _ => found := f :: found
    | .error _ => pure ()
  return found.reverse

def removeOutputs (o : Options) (preExisting : List FilePath) : IO Unit := do
  let keep := preExisting.map pathKey
  for f in o.outputs do
    unless keep.contains (pathKey f) do removeFileIfAny f

def writeOutput (f : FilePath) (out : Output) : IO Unit := do
  IO.FS.writeBinFile f out.bytes
  if out.executable then
    IO.setAccessRights f { user := { read := true, write := true, execution := true }
                           group := { read := true, execution := true }
                           other := { read := true, execution := true } }

def commit (outs : List Output) (preExisting : List FilePath := []) : ExceptT Failure IO Unit := do
  if outs.isEmpty then return
  let keep := preExisting.map pathKey
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let tmp := fun (out : Output) => FilePath.mk s!"{out.path}.tmp.{pid}.{stamp}"
  let fail : List FilePath → FilePath → IO.Error → ExceptT Failure IO Unit := fun renamed f e => do
    for out in outs do removeFileIfAny (tmp out)
    for g in renamed do
      unless keep.contains (pathKey g) do removeFileIfAny g
    failure .usage (cliErr "cli.write" s!"{f}: {e}")
  for out in outs do
    match ← (writeOutput (tmp out) out).toBaseIO with
    | .ok () => pure ()
    | .error e => fail [] out.path e
  let mut renamed : List FilePath := []
  for out in outs do
    match ← (IO.FS.rename (tmp out) out.path).toBaseIO with
    | .ok () => renamed := out.path :: renamed
    | .error e => fail renamed out.path e

structure Plan where
  outputs : Array Output := #[]
  stdout : Array String := #[]

/-! ## Unified counted-cells compilation and verification -/

/-- The refusal of a `String` result the `String`-result gate accepts and whose shape
certificate `strResShapeB` does not read through its byte field. -/
def strResShapeRefusal : String :=
  "strResShape: the shape certificate does not type root 0's result as String.ofByteArray with \
    a field 0 read at ByteArray (strResShapeB)"

/-- Run the proved direct-object grounding gates (`IxCC.Compile.CellsDirect`) for
`ixcc compile -o OUT.o` (at `--grounded`, without `--exe`). Checks the exact theorem hypotheses
of `checkGroundReplayCells{Ext,AExt,AStr,ExtW}{,_opt}_direct` (`dataResShapeB` / `strResShapeB` /
`dataResShapeBW`) and fails closed on any mismatch. -/
private def checkCellsDirectObject (inp : Input) (cfg : Config)
    (lib : Recheck.NatLib.Prepared) (cert : Exe.Cert.CellsGroundedCert)
    (art : RcReplay.CellsArtifact) (isOpt : Bool)
    (limits : Ix.Kernel.Admission.Limits) : Except Err String := do
  if lib.nUser != 1 then
    throw { stage := .cert, code := "ground.multiroot",
            message := s!"the grounded level covers single-root builds only, got {lib.nUser} roots" }
  let some (target, _) := lib.input.program.roots.head?
    | throw { stage := .cert, code := "ground.root", message := "ingested program has no root" }
  let some root0 := art.roots.head?
    | throw { stage := .cert, code := "ground.root", message := "counted-cells artifact has no root" }
  let n := root0.params
  let routeName := if isOpt then "cells-opt" else "cells"
  let optTag := if isOpt then "opt_" else ""
  let wordKinds? := match Compile.paramKindsOfCells art with
    | .ok ts => if ts.any Option.isSome then some ts else none
    | .error _ => none
  match wordKinds? with
  | some ts =>
    let sc ← Compile.checkShapeCellsExtW art lib.entries lib.nUser ts
    let sig ← Compile.checkGroundReplayCellsExtW inp cfg cert art lib.entries ts target limits
    unless IxCC.Correct.dataResShapeBW art.src sc sig.2 ts do
      throw { stage := .cert, code := "ground.ext",
              message := "word parameters: the shape certificate does not read the result at \
                the grounded result type" }
    pure s!"certification: grounded (counted-cells {routeName}; direct object-level: \
      checkGroundReplayCellsExtW_{optTag}direct; not Tier1/Tier2)"
  | none =>
    match Compile.checkShapeCellsExt art lib.entries lib.nUser n with
    | .ok sc =>
      let sig ← Compile.checkGroundReplayCellsExt inp cfg cert art lib.entries n target limits
      unless IxCC.Correct.dataResShapeB art.src sc sig.2 n do
        throw { stage := .cert, code := "ground.ext",
                message := "direct counted-cells object: the shape certificate does not read \
                  the result at the grounded result type" }
      pure s!"certification: grounded (counted-cells {routeName}; direct object-level: \
        checkGroundReplayCellsExt_{optTag}direct; not Tier1/Tier2)"
    | .error eScalar =>
      if eScalar.code.startsWith "shape." then
        match Compile.checkShapeCellsAExt art lib.entries lib.nUser n with
        | .error eT =>
          throw { eScalar with
            message := s!"{eScalar.message}; trap-allowing shape check: {eT.message}" }
        | .ok sc =>
          if Compile.root0StrResult art.src then
            match Compile.checkGroundReplayCellsAStr inp cfg cert art lib.entries n target limits with
            | .error eStr =>
              throw { eStr with message := s!"String-result grounding: {eStr.message}" }
            | .ok () =>
              unless IxCC.Correct.strResShapeB art.src sc n do
                throw { stage := .cert, code := "ground.strResult",
                        message := s!"String-result grounding: {strResShapeRefusal}" }
              pure s!"certification: grounded (counted-cells {routeName}; direct object-level: \
                checkGroundReplayCellsAStr_{optTag}direct; not Tier1/Tier2)"
          else
            let res ← Compile.checkGroundReplayCellsAExt inp cfg cert art lib.entries n target limits
            unless IxCC.Correct.dataResShapeB art.src sc res n do
              throw { stage := .cert, code := "ground.ext",
                      message := "direct counted-cells object (array route): the shape \
                        certificate does not read the result at the grounded result type" }
            pure s!"certification: grounded (counted-cells {routeName}; direct object-level: \
              checkGroundReplayCellsAExt_{optTag}direct; not Tier1/Tier2)"
      else
        throw eScalar

private def withCellsDirectHint (e : Err) : Err :=
  if e.code.startsWith "shape." || e.code.startsWith "ground." || e.code.startsWith "natlib." then
    { e with message := s!"{e.message}; pass --replay-only to accept a replay-only object" }
  else e

/-! ## Argument-Carrying FFI (`--extern-ffi` & Built-In `IxMP` Table) -/

/-- Extract the optional `Ixon.Address → List String` metadata table from `env`
(empty on anonymous closures). -/
def extractAddrNamesOfEnv (env : Ixon.V3.Env) : Std.HashMap Ixon.Address (List String) :=
  match Src.AutoHints.extractNamedMap env with
  | .ok m => Xv.ExternLower.invertNamedMap m
  | .error _ => {}

/-- Decode and fail-closed validate one `.ixffi` (`AccFfiArtifact`) file against `allowedMask`:
checks canonical `E9 17 00 06` wire encoding, `B2M16` `codeHash64`, non-header-only Pure-`v7`
envelope framing (`F9 00`/`F9 02`, `> 141` B), `ExternBlob.wellFormed`, hardened static
CFG / ISA / `[rsp]` / callee-saved LIFO / CT safety (`X86.Stream.checkBlobSafe`), and ISA
feature mask compatibility.

**Soundness gate (P0-1):** Standalone `IxCC` does not import `Ix` / Pure-`v7` Multi-STARK
verification, so unless `(codeBytes, retOffset, abi, codeHash64)` matches one of the 16
Lean-proved built-in `CertBlobs` byte-for-byte, `loadExternFfiFile` rejects fail-closed
(`RC=3`, `extern.ffi.unverified_stark`) unless dev-only `allowUnsafeUnverified = true`
(which is strictly refused by `--grounded`, `verify-exe`, and embedded `.ix.cert` emission).
External non-built-in blobs bind ONLY by content-addressed `specConstAddr` (`declNames := []`,
never by unauthenticated `art.claim.symbolName`). -/
def loadExternFfiFile (path : FilePath) (allowedMask : UInt64)
    (allowUnsafeUnverified : Bool := false) :
    ExceptT Failure IO X86.ExternEntry := do
  let bytes ← phase .usage (readBin path)
  let art ← match X86.decodeAccFfiArtifact bytes with
    | .ok a => pure a
    | .error msg => failure .rejected (cliErr "extern.ffi.decode" s!"{path}: {msg}")
  let blob ← match art.toExternBlob with
    | .ok b => pure b
    | .error msg => failure .rejected (cliErr "extern.ffi.blob" s!"{path}: {msg}")
  unless X86.Stream.checkBlobSafe blob do
    failure .rejected (cliErr "extern.ffi.cfg"
      s!"{path}: blob '{blob.symbolName}' failed static CFG / ISA / rsp / callee-saved / CT validation")
  unless (blob.abi.isaFeatureMask &&& (~~~allowedMask)) == 0 do
    failure .rejected (cliErr "extern.ffi.isa"
      s!"{path}: blob '{blob.symbolName}' requires ISA feature mask 0x{String.ofList (Nat.toDigits 16 blob.abi.isaFeatureMask.toNat)}, \
        exceeding allowed mask 0x{String.ofList (Nat.toDigits 16 allowedMask.toNat)}")
  match X86.IxMP.CertBlobs.findCertifiedBuiltInEntry? blob with
  | some builtInEntry =>
      pure builtInEntry
  | none =>
      if allowUnsafeUnverified then
        IO.eprintln s!"ixcc: [UNVERIFIED EXTERN-FFI — NOT GROUNDED] {path}: admitting unverified \
          external blob '{blob.symbolName}' (bound by specConstAddr only; STARK proof NOT verified)"
        pure {
          blob
          specConstAddr := some art.claim.specConstAddr
          declNames := []
          adapterTag := "direct"
        }
      else
        failure .rejected (cliErr "extern.ffi.unverified_stark"
          s!"{path}: external .ixffi blob '{blob.symbolName}' does not match any of the 16 \
            Lean-proved built-in CertBlobs; standalone IxCC does not verify arbitrary Pure-v7 \
            STARK proofs — verify arbitrary external .ixffi STARK proofs + pinned VKs + ELFLink \
            via IxCCArgument.AccFfi.verifyAccFfiProduction")

/-- Load all `--extern-ffi` `.ixffi` files fail-closed under `allowedMask`. -/
def loadExternFfiTable (paths : List FilePath) (allowedMask : UInt64)
    (allowUnsafeUnverified : Bool := false) :
    ExceptT Failure IO X86.ExternTable := do
  let mut entries : Array X86.ExternEntry := Array.mkEmpty paths.length
  for p in paths do
    let e ← loadExternFfiFile p allowedMask allowUnsafeUnverified
    entries := entries.push e
  pure ⟨entries⟩

/-- Effective certified `ExternTable` for target `isa?`: `.base` uses user `--extern-ffi`
entries only (zero built-in `IxMP` externs, 100% pure Lean portable); `.modern` and `.avx512`
prepend the 16 Stage-1 proved built-in `IxMP` blobs (automatically filtered by `allowedIsaMask`). -/
def effectiveExternTable (isa? : Option Xv.Select.IsaTarget) (extra : X86.ExternTable) :
    X86.ExternTable :=
  match isa? with
  | none | some .base => extra
  | some .modern | some .avx512 =>
      X86.IxMP.CertBlobs.ixmpBuiltInExternTable.append extra

/-- Pure certified counted-cells compiler/replayer: produces (or decodes) a `CellsCert` /
`CellsOptCert` (plain argv-`Nat` or `--stdin` `ByteArray`), enforces `DefAsserts` and written
`@borrowed`/`@unique` contracts, verifies grounded direct objects (`-o`) via `Compile.CellsDirect`,
and when `o.exe` is requested builds and self-verifies the ELF as a grounded Mode `0x03` /
Mode `0x04` `.ix.cert` image or a replay-only trailed/core executable. -/
def compileCellsCertifiedCore (o : Options) (cfg : Config) (inp : Input)
    (certBytes? : Option ByteArray)
    (envBytes : ByteArray := ByteArray.empty)
    (eqBytes : ByteArray := ByteArray.empty)
    (certRoots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (externTable : X86.ExternTable := .empty) :
    Except Err (ByteArray × RcReplay.CellsArtifact × Option ByteArray × Bool ×
      Option CompileClaim × Option IxCC.Correct.Abi × Option String) := do
  let addrNames := extractAddrNamesOfEnv inp.env
  let groundedExe :=
    o.command == "compile" && o.effectiveCertLevel == .grounded && o.embedCert && o.exe.isSome
  if o.command == "compile" && o.effectiveCertLevel == .grounded &&
      !X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable then
    throw { stage := .cert, code := "extern.ffi.unverified_stark",
            message := "grounded compilation rejects unverified external .ixffi blobs; verify \
              arbitrary external .ixffi STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction" }
  let cfgStart :=
    if groundedExe then
      { Config.forInput { names := certRoots } inp with
        isa := some (o.isa.getD .base), requireIsa := o.isa }
    else cfg
  let (cfgUsed, lib, certBytes, gCert, art, isOpt) ← match certBytes? with
    | some certBytes => do
      let lib ← Recheck.NatLib.prepare inp
      let cfg' := cfgStart.forInput lib.input
      match Recheck.Codec.cellsRouteOf? certBytes with
      | some .cells =>
        let cert ← RcReplay.decodeCells certBytes
        let art ←
          if o.stdin then do
            let a ← RcReplay.runCellsBytesWithExterns externTable addrNames cfg'
              lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd a cert
            pure a
          else do
            let a ← RcReplay.runCellsWithExterns externTable addrNames cfg'
              lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd a cert
            pure a
        pure (cfg', lib, certBytes, Exe.Cert.CellsGroundedCert.unopt cert, art, false)
      | some .cellsOpt =>
        let cert ← RcReplay.decodeCellsOpt certBytes
        let art ←
          if o.stdin then do
            let a ← RcReplay.runOptCellsBytesWithExterns externTable addrNames cfg'
              lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd a cert
            pure a
          else do
            let a ← RcReplay.runOptCellsWithExterns externTable addrNames cfg'
              lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd a cert
            pure a
        pure (cfg', lib, certBytes, Exe.Cert.CellsGroundedCert.opt cert, art, true)
      | none =>
        throw { stage := .cert, code := "cert.parse",
                message := "not a counted-cells certificate file" }
    | none =>
      if o.opt then
        withRetry cfgStart fun cfgAttempt => do
          let (lib, cert, art) ←
            if o.stdin then
              RcReplay.produceOptCellsBytesPrepared cfgAttempt inp {} externTable addrNames
            else
              RcReplay.produceOptCellsPrepared cfgAttempt inp {} externTable addrNames
          Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd art cert
          pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCellsOpt cert,
            Exe.Cert.CellsGroundedCert.opt cert, art, true)
      else
        withRetry cfgStart fun cfgAttempt => do
          let (lib, cert, art) ←
            if o.stdin then
              RcReplay.produceCellsBytesPrepared cfgAttempt inp {} externTable addrNames
            else
              RcReplay.produceCellsPrepared cfgAttempt inp {} externTable addrNames
          Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd art cert
          pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCells cert,
            Exe.Cert.CellsGroundedCert.unopt cert, art, false)
  if o.exe.isSome then
    if groundedExe then
      if lib.nUser == 0 then
        throw { stage := .cert, code := "ground.root",
                message := "the grounded level requires at least 1 user root" }
      let useV4 := o.isa == some .avx512
      let isaNonBase := o.isa == some .modern
      if o.stdin then
        let scStdinOk (sc : SrcShape.Cert) : Bool :=
          SrcShape.certOkT art.src sc &&
          Exe.Cert.cellsBoolEnumOkB art.src sc &&
          Exe.Cert.cellsEntriesShapeOkB art.src sc lib.entries &&
          Exe.Cert.cellsExtraUserRootsOkB art.src sc lib.nUser &&
          match art.roots.head?.bind (Exe.rootByteArrayIds? art.src), art.src.roots.head? with
          | some ids, some (_, rootCId) =>
            match IxCC.Correct.resTy art.src rootCId with
            | some .nat => (SrcShape.findByteRootShapeT? art.src sc ids rootCId .nat).isSome
            | some (.enum B) => (SrcShape.findByteRootShapeT? art.src sc ids rootCId (.enum B)).isSome
            | none => false
          | _, _ => false
        let scT := SrcShape.Produce.produceAllT art.src (art.src.roots.map (·.2))
        let sc :=
          if scStdinOk scT then scT
          else
            let scScalar := SrcShape.Produce.produceAll art.src (art.src.roots.map (·.2))
            if scStdinOk scScalar then scScalar else scT
        let shapeBytes := Shape.Codec.encode sc
        if useV4 then
          let (shipped, claim) ← Exe.Cert.buildCellsGroundedBytesExeV4 inp certRoots isOpt
            (o.isa.getD .base) certBytes art o.layout envBytes eqBytes shapeBytes
          let vg ← Exe.Cert.verifyCellsExeBytesGroundedBytesV4WithExterns externTable
            extractAddrNamesOfEnv shipped none none limits
          pure (certBytes, art, some shipped, isOpt, some claim, some vg.abi, none)
        else
          let (shipped, claim) ← Exe.Cert.buildCellsGroundedBytesExe inp certRoots isOpt isaNonBase
            certBytes art o.layout envBytes eqBytes shapeBytes
          let vg ← Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns externTable
            extractAddrNamesOfEnv shipped none none limits
          pure (certBytes, art, some shipped, isOpt, some claim, some vg.abi, none)
      else
        let scScalar := SrcShape.Produce.produceAll art.src (art.src.roots.map (·.2))
        let rootOkScalar :=
          match art.src.roots.head? with
          | some (_, rootCId) =>
            match IxCC.Correct.resTy art.src rootCId with
            | some res =>
              IxCC.Correct.shapeRootB art.src scScalar rootCId
                (IxCC.Correct.arityOf art.src rootCId) res
            | none => false
          | none => false
        let sc :=
          if SrcShape.certOk art.src scScalar &&
              rootOkScalar &&
              Exe.Cert.cellsExtraUserRootsOkB art.src scScalar lib.nUser &&
              Exe.Cert.cellsBoolEnumOkB art.src scScalar &&
              Exe.Cert.cellsEntriesShapeOkB art.src scScalar lib.entries then
            scScalar
          else
            SrcShape.Produce.produceAllT art.src (art.src.roots.map (·.2))
        let shapeBytes := Shape.Codec.encode sc
        if useV4 then
          let (shipped, claim) ← Exe.Cert.buildCellsGroundedExeV4 inp certRoots isOpt
            (o.isa.getD .base) certBytes art o.layout envBytes eqBytes shapeBytes
          let vg ← Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable
            extractAddrNamesOfEnv shipped none none limits
          pure (certBytes, art, some shipped, isOpt, some claim, some vg.abi, none)
        else
          let (shipped, claim) ← Exe.Cert.buildCellsGroundedExe inp certRoots isOpt isaNonBase
            certBytes art o.layout envBytes eqBytes shapeBytes
          let vg ← Exe.Cert.verifyCellsExeBytesGroundedWithExterns externTable
            extractAddrNamesOfEnv shipped none none limits
          pure (certBytes, art, some shipped, isOpt, some claim, some vg.abi, none)
    else if o.stdin then
      let ⟨_, ce⟩ ← RcReplay.buildCellsBytesExe art o.layout
      if o.embedCert then
        let shipped ← Exe.Cert.attachCellsTrailer ce.checked.bytes certBytes
        unless X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes shipped do
          throw { stage := .exe, code := "exe.cert.trailer",
                  message := X86.Exe.Cert.CertError.trailerMismatch.render }
        pure (certBytes, art, some shipped, isOpt, none, none, none)
      else
        pure (certBytes, art, some ce.checked.bytes, isOpt, none, none, none)
    else
      let ⟨_, ce⟩ ← RcReplay.buildCellsExe art o.layout
      if o.embedCert then
        let shipped ← Exe.Cert.attachCellsTrailer ce.checked.bytes certBytes
        if isOpt then
          let _ ← Exe.Cert.verifyCellsOptTrailedExeBytes cfgUsed lib.input.program lib.entries
            lib.nUser lib.diags o.layout shipped
          pure (certBytes, art, some shipped, isOpt, none, none, none)
        else
          let _ ← Exe.Cert.verifyCellsTrailedExeBytes cfgUsed lib.input.program lib.entries
            lib.nUser lib.diags o.layout shipped
          pure (certBytes, art, some shipped, isOpt, none, none, none)
      else
        if isOpt then
          let _ ← Exe.Cert.verifyCellsOptExeBytes cfgUsed lib.input.program lib.entries
            lib.nUser lib.diags o.layout certBytes ce.checked.bytes
          pure (certBytes, art, some ce.checked.bytes, isOpt, none, none, none)
        else
          let _ ← Exe.Cert.verifyCellsExeBytes cfgUsed lib.input.program lib.entries
            lib.nUser lib.diags o.layout certBytes ce.checked.bytes
          pure (certBytes, art, some ce.checked.bytes, isOpt, none, none, none)
  else if o.command == "compile" && o.effectiveCertLevel == .grounded &&
      o.out.isSome && !o.stdin then
    let directLine ← (checkCellsDirectObject lib.input cfgUsed lib gCert art isOpt limits).mapError
      withCellsDirectHint
    pure (certBytes, art, none, isOpt, none, none, some directLine)
  else
    pure (certBytes, art, none, isOpt, none, none, none)

/-- Pure certified counted-cells executable verifier for replay-only `.ix.cert`-trailed
or bare-core executables paired with an external counted-cells certificate. -/
def verifyCellsExeCore (cfg : Config) (inp : Input) (layout : X86.Exe.Layout)
    (exeBytes : ByteArray) (certBytes? : Option ByteArray) :
    Except Err (String × X86.Exe.Input × RcReplay.CellsArtifact × Nat × Nat) := do
  let lib ← Recheck.NatLib.prepare inp
  let cfg' := cfg.forInput lib.input
  match certBytes? with
  | some certBytes =>
    match Recheck.Codec.cellsRouteOf? certBytes with
    | some .cells =>
      let v ← Exe.Cert.verifyCellsExeBytes cfg' lib.input.program lib.entries lib.nUser
        lib.diags layout certBytes exeBytes
      Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd v.art v.cert
      pure ("cells", v.input, v.art, exeBytes.size, certBytes.size)
    | some .cellsOpt =>
      let v ← Exe.Cert.verifyCellsOptExeBytes cfg' lib.input.program lib.entries lib.nUser
        lib.diags layout certBytes exeBytes
      Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd v.art v.cert
      pure ("cells-opt", v.input, v.art, exeBytes.size, certBytes.size)
    | none =>
      throw { stage := .cert, code := "cert.parse",
              message := "not a counted-cells certificate file" }
  | none =>
    let (coreSz, certBytes) ← (X86.Exe.Cert.extractTrailer exeBytes).mapError fun e =>
      { stage := .exe, code := "exe.trailer", message := e.render }
    match Recheck.Codec.cellsRouteOf? certBytes with
    | some .cells =>
      let v ← Exe.Cert.verifyCellsTrailedExeBytes cfg' lib.input.program lib.entries lib.nUser
        lib.diags layout exeBytes
      Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd v.art v.cert
      pure ("cells", v.input, v.art, coreSz, certBytes.size)
    | some .cellsOpt =>
      let v ← Exe.Cert.verifyCellsOptTrailedExeBytes cfg' lib.input.program lib.entries lib.nUser
        lib.diags layout exeBytes
      Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd v.art v.cert
      pure ("cells-opt", v.input, v.art, coreSz, certBytes.size)
    | none =>
      throw { stage := .cert, code := "cert.parse",
              message := "trailer does not carry a counted-cells certificate" }

/-- Verify a self-contained Mode `0x03` grounded counted-cells executable (either plain-argv or
`--stdin`, dispatched automatically from `payload.isStdin`). Passes `extEq? := none` (hints come
from the embedded Mode `0x03` trailer rather than `--equations`). -/
private def verifyMode03Plan (o : Options) (limits : Ix.Kernel.Admission.Limits)
    (exeBytes : ByteArray) (tRead : Nat) : ExceptT Failure IO Plan := do
  let extEnv? ← phase .usage (match o.closure with
    | some cf => some <$> readBin cf
    | none => pure none)
  let payloadHdr ← phase .rejected (lift fun _ => do
    let (_, payloadBytes) ← (Exe.Cert.extractTrailerStrict exeBytes).mapError fun e =>
      { stage := .exe, code := "exe.cert.trailer", message := e.render }
    Exe.Cert.CellsGroundedPayload.decode payloadBytes)
  let effIsa : Xv.Select.IsaTarget := if payloadHdr.isaV3 then .modern else .base
  let extraExterns ← loadExternFfiTable o.externFfi (Xv.ExternLower.allowedIsaMask (some effIsa)) false
  let effExterns := effectiveExternTable (some effIsa) extraExterns
  let ((isStdin, isOpt, claim, abi, layout, rootNames, art, coreSize, payloadSize, objectSize),
      tVerify) ← phase .rejected (timed (lift fun _ => do
    if payloadHdr.isStdin then
      let res := Exe.Cert.verifyCellsExeBytesGroundedBytesWithExterns effExterns
        extractAddrNamesOfEnv exeBytes extEnv? none limits
      let vg ← match res with
        | .ok v => pure v
        | .error e =>
            if payloadHdr.isaV3 && extraExterns.isEmpty then
              Exe.Cert.verifyCellsExeBytesGroundedBytes exeBytes extEnv? none limits
            else throw e
      pure (true, vg.isOpt, vg.claim, vg.abi, vg.layout, vg.rootNames, vg.art,
        vg.coreSize, vg.payloadSize, vg.objectSize)
    else
      let res := Exe.Cert.verifyCellsExeBytesGroundedWithExterns effExterns
        extractAddrNamesOfEnv exeBytes extEnv? none limits
      let vg ← match res with
        | .ok v => pure v
        | .error e =>
            if payloadHdr.isaV3 && extraExterns.isEmpty then
              Exe.Cert.verifyCellsExeBytesGrounded exeBytes extEnv? none limits
            else throw e
      pure (false, vg.isOpt, vg.claim, vg.abi, vg.layout, vg.rootNames, vg.art,
        vg.coreSize, vg.payloadSize, vg.objectSize)))
  let req := Exe.Cert.requiredIsaOf art.backend.program
  if let some t := o.isa then
    unless req.within t do
      failure .rejected (Exe.err "exe.isa"
        s!"the executable requires {req.render}, beyond the --isa {isaName t} requirement")
  if let some t := o.expectTarget then
    unless claim.target == t do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names target {claim.target}, not {t} (--expect-target)")
  if let some e := o.expectEnv then
    unless claim.env == e do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names environment root {claim.env}, not {e} (--expect-env)")
  let routeName := if isOpt then "cells-opt" else "cells"
  let kindTag := if isStdin then " stdin" else ""
  let roleTable := match claim.roleTable with
    | some r => toString r
    | none => "none (an unbound environment)"
  let exeHash := Ixon.Address.blake3Pure exeBytes
  let mut out := #[
    s!"executable verified (counted-cells {routeName}{kindTag}, mode 0x03): target {claim.target}, \
      policy {repr claim.policy}, arity {claim.abiArity}, core {coreSize} bytes, \
      .ix.cert {payloadSize} bytes, object {objectSize} bytes \
      (blake3 {claim.elfHash}; object-hash), elf {exeBytes.size} bytes (blake3 {exeHash})",
    s!"digests: object-hash {claim.elfHash}, elf-blake3 {exeHash}",
    s!"environment: root {claim.env}, role table {roleTable}"]
  if o.expectTarget.isNone then
    out := out.push "warning: no expected target supplied. Check --expect-target \
      against an independent pin."
  if o.expectEnv.isNone then
    out := out.push "warning: no expected environment supplied. Check --expect-env \
      against an independent pin."
  out := out ++ abiLines abi
  out := out.push s!"certification: grounded (counted-cells {routeName}{kindTag}; mode 0x03 .ix.cert \
    self-contained executable verified)"
  out := out.push s!"requires: {req.render}"
  if o.stats then
    out := out.push s!"layout: stack {layout.stack} bytes, region {layout.region} \
      bytes, unauthenticated root names {repr rootNames}"
    out := out.push s!"time: read {tRead} ms, verify {tVerify} ms"
  return { stdout := out }

/-- Verify a self-contained Mode `0x04` grounded counted-cells executable carrying structured
`IsaTarget` and `requiredFeatures`. -/
private def verifyMode04Plan (o : Options) (limits : Ix.Kernel.Admission.Limits)
    (exeBytes : ByteArray) (tRead : Nat) : ExceptT Failure IO Plan := do
  let extEnv? ← phase .usage (match o.closure with
    | some cf => some <$> readBin cf
    | none => pure none)
  let payloadHdr ← phase .rejected (lift fun _ => do
    let (_, payloadBytes) ← (Exe.Cert.extractTrailerStrict exeBytes).mapError fun e =>
      { stage := .exe, code := "exe.cert.trailer", message := e.render }
    Exe.Cert.CellsGroundedPayloadV4.decode payloadBytes)
  let extraExterns ← loadExternFfiTable o.externFfi
    (Xv.ExternLower.allowedIsaMask (some payloadHdr.isaTarget)) false
  let effExterns := effectiveExternTable (some payloadHdr.isaTarget) extraExterns
  let ((isStdin, isOpt, isaTarget, requiredFeatures, claim, abi, layout, rootNames, art,
      coreSize, payloadSize, objectSize),
      tVerify) ← phase .rejected (timed (lift fun _ => do
    if payloadHdr.isStdin then
      let res := Exe.Cert.verifyCellsExeBytesGroundedBytesV4WithExterns effExterns
        extractAddrNamesOfEnv exeBytes extEnv? none limits
      let vg ← match res with
        | .ok v => pure v
        | .error e =>
            if payloadHdr.isaTarget != .base && extraExterns.isEmpty then
              Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exeBytes extEnv? none limits
            else throw e
      pure (true, vg.isOpt, vg.isaTarget, vg.requiredFeatures, vg.claim, vg.abi, vg.layout,
        vg.rootNames, vg.art, vg.coreSize, vg.payloadSize, vg.objectSize)
    else
      let res := Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns effExterns
        extractAddrNamesOfEnv exeBytes extEnv? none limits
      let vg ← match res with
        | .ok v => pure v
        | .error e =>
            if payloadHdr.isaTarget != .base && extraExterns.isEmpty then
              Exe.Cert.verifyCellsExeBytesGroundedV4 exeBytes extEnv? none limits
            else throw e
      pure (false, vg.isOpt, vg.isaTarget, vg.requiredFeatures, vg.claim, vg.abi, vg.layout,
        vg.rootNames, vg.art, vg.coreSize, vg.payloadSize, vg.objectSize)))
  let req := Exe.Cert.requiredIsaOf art.backend.program
  if let some t := o.isa then
    unless req.within t && t.allowsFeatures requiredFeatures do
      failure .rejected (Exe.err "exe.isa"
        s!"the executable requires {req.render} (features 0x{String.ofList (Nat.toDigits 16 requiredFeatures.toNat)}), \
          beyond the --isa {isaName t} requirement")
  if let some t := o.expectTarget then
    unless claim.target == t do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names target {claim.target}, not {t} (--expect-target)")
  if let some e := o.expectEnv then
    unless claim.env == e do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names environment root {claim.env}, not {e} (--expect-env)")
  let routeName := if isOpt then "cells-opt" else "cells"
  let kindTag := if isStdin then " stdin" else ""
  let roleTable := match claim.roleTable with
    | some r => toString r
    | none => "none (an unbound environment)"
  let exeHash := Ixon.Address.blake3Pure exeBytes
  let mut out := #[
    s!"executable verified (counted-cells {routeName}{kindTag}, mode 0x04): target {claim.target}, \
      policy {repr claim.policy}, arity {claim.abiArity}, isa {isaTarget.name}, \
      features 0x{String.ofList (Nat.toDigits 16 requiredFeatures.toNat)}, \
      core {coreSize} bytes, .ix.cert {payloadSize} bytes, object {objectSize} bytes \
      (blake3 {claim.elfHash}; object-hash), elf {exeBytes.size} bytes (blake3 {exeHash})",
    s!"digests: object-hash {claim.elfHash}, elf-blake3 {exeHash}",
    s!"environment: root {claim.env}, role table {roleTable}"]
  if o.expectTarget.isNone then
    out := out.push "warning: no expected target supplied. Check --expect-target \
      against an independent pin."
  if o.expectEnv.isNone then
    out := out.push "warning: no expected environment supplied. Check --expect-env \
      against an independent pin."
  out := out ++ abiLines abi
  out := out.push s!"certification: grounded (counted-cells {routeName}{kindTag}; mode 0x04 .ix.cert \
    self-contained executable verified)"
  out := out.push s!"requires: {req.render}"
  if o.stats then
    out := out.push s!"layout: stack {layout.stack} bytes, region {layout.region} \
      bytes, unauthenticated root names {repr rootNames}"
    out := out.push s!"time: read {tRead} ms, verify {tVerify} ms"
  return { stdout := out }

/-- `verify-exe`, verifying grounded Mode `0x03` / Mode `0x04` `.ix.cert` counted-cells
executables by default, or replay-only counted-cells executables when `--replay-only` is passed. -/
def verifyPlan (o : Options) (limits : Ix.Kernel.Admission.Limits) : ExceptT Failure IO Plan := do
  let some f := o.verifyExe | failure .usage (cliErr "cli.args" "no executable given")
  let (exeBytes, tRead) ← phase .usage (timed (readBin f))
  let trailerHeader :=
    if o.cert.isNone then
      match Exe.Cert.extractTrailerStrict exeBytes with
      | .ok (_, payloadBytes) =>
        if (Exe.Cert.CellsGroundedPayloadV4.stripHeader? payloadBytes).isSome then some 4
        else if (Exe.Cert.CellsGroundedPayload.stripHeader? payloadBytes).isSome then some 3
        else none
      | .error _ => none
    else none
  if trailerHeader == some 4 then
    return (← verifyMode04Plan o limits exeBytes tRead)
  if trailerHeader == some 3 then
    return (← verifyMode03Plan o limits exeBytes tRead)
  if o.effectiveCertLevel == .grounded then
    failure .rejected (Exe.err "exe.cert.level"
      "verify-exe requires a Mode 0x03 or Mode 0x04 grounded .ix.cert executable \
        (pass --replay-only to verify a replay-only counted-cells executable)")
  if o.closure.isNone then
    failure .usage (cliErr "cli.args"
      "verify-exe requires --closure FILE for non-Mode-0x03 executables")
  if o.expectTarget.isSome || o.expectEnv.isSome then
    failure .usage (cliErr "cli.args"
      "--expect-target and --expect-env apply only to grounded Mode 0x03 .ix.cert executables")
  if !o.externFfi.isEmpty then
    let _ ← loadExternFfiTable o.externFfi (Xv.ExternLower.allowedIsaMask o.isa) false
  let (inp, tIngress) ← phase .declined do
    let some closure := o.closure | throw (cliErr "cli.args" "no closure")
    let (bytes, _) ← timed (readBin closure)
    let ((inp, _, _, _), tIng) ← timed (ingressAuto bytes o.roots limits false)
    pure (inp, tIng)
  let certBytes? ← match o.cert with
    | some cf => some <$> phase .usage (readBin cf)
    | none => pure none
  let cfg := { Config.forInput {} inp with isa := some (o.isa.getD .base), requireIsa := o.isa }
  let ((routeName, einp, art, coreSz, certSz), tVerify) ← phase .rejected (timed (lift fun _ =>
    verifyCellsExeCore cfg inp o.layout exeBytes certBytes?))
  let req := Exe.Cert.requiredIsaOf art.backend.program
  if let some t := o.isa then
    unless req.within t do
      failure .rejected (Exe.err "exe.isa"
        s!"the executable requires {req.render}, beyond the --isa {isaName t} requirement")
  let objHash := Ixon.Address.blake3Pure art.object
  let exeHash := Ixon.Address.blake3Pure exeBytes
  let mut out := #[
    s!"executable verified (counted-cells {routeName}): root {einp.root}, arity {einp.arity}, \
      core {coreSz} bytes, cert {certSz} bytes, object {art.object.size} bytes \
      (blake3 {objHash}; object-hash), elf {exeBytes.size} bytes (blake3 {exeHash})",
    s!"digests: object-hash {objHash}, elf-blake3 {exeHash}",
    s!"certification: replay-only (counted-cells {routeName} executable verified)",
    s!"requires: {req.render}"]
  if o.stats then
    out := out.push s!"layout: stack {o.layout.stack} bytes, region {o.layout.region} bytes"
    out := out.push s!"time: read {tRead} ms, ingress {tIngress} ms, verify {tVerify} ms"
  return { stdout := out }

/-- Deterministic `workers`-way parallel `RcReplay.produceCellsLowered`: runs
`Own.Plain.plainLowerFirPar`, `Certificate.checkParamTotalPar`,
`Live.liveMapCellsFullPar`, `Live.liveMapArrCellsPar`, `Live.liveMapWithArrCellsPar`,
`Live.liveMapPar`, `Certificate.proposalNatCellsPar`, and `Certificate.admitNatCellsPar`
across `workers`. Provably identical to `RcReplay.produceCellsLowered`
(`produceCellsLoweredPar_eq`). -/
def produceCellsLoweredPar (workers : Nat) (cfg : Config) (front : RcReplay.ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) (ll : Rt.Rc.Array.ListLayout) :
    Except Err RcReplay.ProducedCellsLowered := do
  let boxed := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let fir := Own.Plain.plainLowerFirPar workers boxed
  (Own.Plain.Certificate.checkParamTotalPar workers Anf.maxParamTotal fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let enriched := Own.Plain.enrichFirContracts front.src boxed
  let writtenFir := Own.Plain.enrichWrittenContractsFrom front.src front.anf fir
  let slow ← NatLib.slowChecked fir natLibEntries nUser diags
  let tryCellsOwn (bodies : Src.NatMap Own.Plain.Code) (borrows : Own.Plain.BorrowSigs)
      (uniqs : Own.Plain.UniqSigs) : Except Err RcReplay.ProducedCellsLowered := do
    let ownP := Own.Plain.Certificate.proposalNatCellsPar workers fir bodies borrows uniqs
    RcReplay.checkProposalFits ownP
    let admittedOwn ← (Own.Plain.Certificate.admitNatCellsPar workers fir ownP).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    (Own.Plain.writtenHonouredE writtenFir admittedOwn.borrows admittedOwn.uniqs).mapError
      fun message => { stage := .cert, code := "assert.contract.written", message }
    let some candidate := Cfg.Rc.generate fir admittedOwn.bodies |
      throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
    unless Cfg.Rc.checkScopedProgramN true fir admittedOwn.bodies candidate
        admittedOwn.borrows admittedOwn.uniqs do
      throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
    let lowered ← (Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } fir admittedOwn.bodies
        candidate admittedOwn.borrows admittedOwn.uniqs ll (natCells := true)
        (slow := slow)).mapError fun message =>
      { stage := .rt, code := "rc.lower", message }
    pure { fir, ownP, admittedOwn, cfg := candidate, slow, lowered }
  let isFallbackRefusal (e : Err) : Bool :=
    e.code == "cert.parse" || e.code == "own.plain" ||
    e.code == "rc.cfg" || e.code == "rc.scope"
  let arrL := Cfg.Rc.ArrayNative.verifiedArrLayoutCells fir
  let noReset : Src.NatMap Own.Plain.Live.VSet :=
    arrL.vars.map fun m => m.map fun _ => ()
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapCellsFullPar workers enriched noReset
  match tryCellsOwn fbipBodies fbipBorrows fbipUniqs with
  | .ok pl => pure pl
  | .error e =>
    let tryArr (onWrittenOnly : Bool) : Except Err RcReplay.ProducedCellsLowered := do
      let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArrCellsPar workers enriched
      if onWrittenOnly && !Own.Plain.writtenHonoured writtenFir arrBorrows arrUniqs then
        throw e
      match tryCellsOwn arrBodies arrBorrows arrUniqs with
      | .ok pl => pure pl
      | .error e' =>
        if !isFallbackRefusal e' then throw e'
        else
          let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArrCellsPar workers enriched
          match tryCellsOwn bBodies bBorrows .leaf with
          | .ok pl => pure pl
          | .error e'' =>
            if !isFallbackRefusal e'' then throw e''
            else
              let bodies := Own.Plain.Live.liveMapPar workers enriched true
              tryCellsOwn bodies .leaf .leaf
    if isFallbackRefusal e then tryArr false
    else if e.code == "assert.contract.written" then tryArr true
    else throw e

/-- **Kernel-proved equality (`produceCellsLoweredPar_eq`)**: parallel counted-cells
ownership + lowering returns the exact same `Except Err ProducedCellsLowered` as
sequential `RcReplay.produceCellsLowered` for every `workers`. -/
theorem produceCellsLoweredPar_eq (workers : Nat) (cfg : Config) (front : RcReplay.ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) (ll : Rt.Rc.Array.ListLayout) :
    produceCellsLoweredPar workers cfg front natLibEntries nUser diags ll =
      RcReplay.produceCellsLowered cfg front natLibEntries nUser diags ll := by
  have hPlain : Own.Plain.plainLowerFirPar workers = Own.Plain.plainLowerFir :=
    funext (Own.Plain.plainLowerFir_par_eq workers)
  have hParams : Own.Plain.Certificate.checkParamTotalPar workers =
      Own.Plain.Certificate.checkParamTotal :=
    funext fun lim => funext fun F => Own.Plain.Certificate.checkParamTotal_par_eq workers lim F
  have hProp : Own.Plain.Certificate.proposalNatCellsPar workers =
      Own.Plain.Certificate.proposalNatCells :=
    funext fun F => funext fun b => funext fun br => funext fun u =>
      Own.Plain.Certificate.proposalNatCells_par_eq workers F b br u
  have hBud : Own.Plain.Certificate.capturedBudgetPar workers =
      Own.Plain.Certificate.capturedBudget :=
    funext (Own.Plain.Certificate.capturedBudget_par_eq workers)
  have hArr : Own.Plain.Live.liveMapArrCellsPar workers = Own.Plain.Live.liveMapArrCells :=
    funext (Own.Plain.Live.liveMapArrCells_par_eq workers)
  have hWithArr : Own.Plain.Live.liveMapWithArrCellsPar workers =
      Own.Plain.Live.liveMapWithArrCells :=
    funext (Own.Plain.Live.liveMapWithArrCells_par_eq workers)
  unfold produceCellsLoweredPar RcReplay.produceCellsLowered
  simp (config := { zeta := false, zetaHave := false }) only [hPlain, hParams, hProp, hBud, hArr,
    hWithArr, Own.Plain.Certificate.admitNatCells_par_eq, Own.Plain.Live.liveMapCellsFull_par_eq,
    Own.Plain.Live.liveMap_par_eq]
  generalize Cfg.Rc.NatCells.Box.run front.firRawOpt = boxed
  rfl

/-- Untrusted producer-side parallel & incremental certificate builder for certified `compile`:
accelerates front-end `Own.Plain` (`cellsFrontPar` + `produceCellsLoweredPar`), per-function
`Select` + `Alloc` + `Stacking` (`Incremental.PerFunc.runBackendPerFuncCached` with optional
`cacheCfg?`), and parallel `Stacking.runPar` + `Backend.Par.tunnelPar` + `Backend.Par.orderProducePar`,
encodes the candidate `CellsCert`/`CellsOptCert`, and hands it off to the 100% uncached trusted
replay checker (`compileCellsCertifiedCore` → `RcReplay.run*CellsWithExterns`). Note: when
`o.opt = true`, `Lir.Opt.runTraced` runs uncached to generate the replay trace while back-end
per-function stages (`Select` + `Alloc` + `Stacking`) use the disk cache. Zero TCB expansion. -/
private def produceCellsCertBytesCached (o : Options) (cfgStart : Config) (inp : Input)
    (cacheCfg? : Option Incremental.Store.CacheConfig) (workers : Nat)
    (externTable : X86.ExternTable) (addrNames : Std.HashMap Ixon.Address (List String)) :
    ExceptT Err IO (ByteArray × Incremental.Store.CacheStats) := do
  let workers := min workers Incremental.PerFunc.maxWorkers
  let tFront0 ← IO.monoMsNow
  let (_, cfg', front, pl) ← ExceptT.mk (IO.lazyPure fun _ => do
    let (lib, cfg', front) ← Recheck.NatCells.cellsFrontPar workers cfgStart inp
    let pl ← produceCellsLoweredPar workers cfg' front lib.entries lib.nUser lib.diags {}
    pure (lib, cfg', front, pl))
  let frontMs := (← IO.monoMsNow) - tFront0
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let baseFlags : Incremental.Key.CompileFlags :=
    { isa := cfg'.isa
      opt := o.opt
      allowRbp := cfg'.env.allowRbp
      packedExports := false
      natCells := true
      relaxShort := true
      alignLoops := true
      externsEnabled := !externTable.isEmpty
      copyGateHash := Incremental.Key.copyGateHash cfg'.copyGate
      denyHash := Incremental.Key.defaultDenyHash
      passParams := {} }
  let tBack0 ← IO.monoMsNow
  if o.opt then
    let preLir := Recheck.NatCells.stubCellsProgram pl.lowered.runtime.program
    let deny := Recheck.OptReplay.optDeny cfg' pl.cfg.base preLir
    let flags : Incremental.Key.CompileFlags :=
      { baseFlags with denyHash := Incremental.Key.copyDenyHash deny }
    let (optLir, optTrace) := Lir.Opt.runTraced preLir deny
    let (compactLir, gcMap) := Lir.Gc.compactExports optLir
    let reps := Lir.Gc.remapReps gcMap (Recheck.NatCells.cellsReps pl.lowered)
    let rcEnv := Recheck.OptReplay.remapXlEnv gcMap (layout.arrEnv cfg'.env)
    let extCtx? : Option Incremental.PerFunc.ExternLowerCtx :=
      if externTable.isEmpty then none
      else some { externTable, src := front.src, fir := pl.fir, gcMap, addrNames }
    let be ← ExceptT.mk <| do
      match ← Incremental.PerFunc.runBackendPerFuncCached cacheCfg? flags workers cfg'.isa
          rcEnv compactLir extCtx? with
      | .ok r => pure (.ok r)
      | .error e => pure (.error (Incremental.Driver.recheckErrOfFunc e))
    let tLay0 ← IO.monoMsNow
    let stacked ← lift fun _ =>
      (Xv.Stacking.runPar workers be.lprogram be.frames reps rcEnv).mapError (Err.ofBackend ∘ .stacking)
    let order := Backend.Par.orderProducePar workers (Backend.Par.tunnelPar workers stacked.program) stacked.shape
    let base : Recheck.Cert :=
      { table := front.tableCert, relevance := front.relevance, mid := front.mid,
        alloc := be.allocOuts, frames := be.frames, order, allowRbp := cfg'.env.allowRbp }
    let cert : RcReplay.CellsOptCert := { cells := { base, own := pl.ownP }, trace := optTrace }
    let tNow ← IO.monoMsNow
    let stats : Incremental.Store.CacheStats :=
      { xvSelect := be.selectStats
        xvAllocStack := be.allocStackStats
        backendCombined := be.combinedStats
        frontMs
        layFinishMs := tNow - tLay0
        totalMs := frontMs + (tNow - tBack0) }
    pure (RcReplay.encodeCellsOpt cert, stats)
  else
    let flags := baseFlags
    let reps := Recheck.NatCells.cellsReps pl.lowered
    let rcEnv := layout.arrEnv cfg'.env
    let gcMap := ((List.range pl.lowered.runtime.program.funcs.size).map some).toArray
    let extCtx? : Option Incremental.PerFunc.ExternLowerCtx :=
      if externTable.isEmpty then none
      else some { externTable, src := front.src, fir := pl.fir, gcMap, addrNames }
    let be ← ExceptT.mk <| do
      match ← Incremental.PerFunc.runBackendPerFuncCached cacheCfg? flags workers cfg'.isa
          rcEnv pl.lowered.runtime.program extCtx? with
      | .ok r => pure (.ok r)
      | .error e => pure (.error (Incremental.Driver.recheckErrOfFunc e))
    let tLay0 ← IO.monoMsNow
    let stacked ← lift fun _ =>
      (Xv.Stacking.runPar workers be.lprogram be.frames reps rcEnv).mapError (Err.ofBackend ∘ .stacking)
    let order := Backend.Par.orderProducePar workers (Backend.Par.tunnelPar workers stacked.program) stacked.shape
    let base : Recheck.Cert :=
      { table := front.tableCert, relevance := front.relevance, mid := front.mid,
        alloc := be.allocOuts, frames := be.frames, order, allowRbp := cfg'.env.allowRbp }
    let cert : RcReplay.CellsCert := { base, own := pl.ownP }
    let tNow ← IO.monoMsNow
    let stats : Incremental.Store.CacheStats :=
      { xvSelect := be.selectStats
        xvAllocStack := be.allocStackStats
        backendCombined := be.combinedStats
        frontMs
        layFinishMs := tNow - tLay0
        totalMs := frontMs + (tNow - tBack0) }
    pure (RcReplay.encodeCells cert, stats)

/-- `compile` and `check-cert` on the unified counted-cells backend. -/
def compilePlan (o : Options) (limits : Ix.Kernel.Admission.Limits) : ExceptT Failure IO Plan := do
  let cacheCfg? : Option Incremental.Store.CacheConfig :=
    if o.command == "compile" && !o.noCache then
      o.cacheDir.map fun dir => { dir }
    else none
  if o.noEmbedCert then
    IO.eprintln "ixcc: note: --no-embed-cert: the executable carries no certificate and no \
      end-to-end claim"
  let (bytes, eqBytes, inp, certRoots, ingressMs) ← phase .declined do
    let some closure := o.closure | throw (cliErr "cli.args" "no closure")
    let (bytes, readMs) ← timed (readBin closure)
    let ((inp, _, _, eqBytes), autoMs) ← timed (ingressAuto bytes o.roots limits o.embedCert o.stats)
    if o.stats then
      IO.eprintln s!"[stage] ingress: {readMs + autoMs} ms (read={readMs} ms, auto={autoMs} ms, consts={inp.program.size})"
      (← IO.getStderr).flush
    pure (bytes, eqBytes, inp, inp.names, readMs + autoMs)
  let cfg := { Config.forInput {} inp with isa := some (o.isa.getD .base), requireIsa := o.isa }
  let allowUnsafeExterns :=
    o.unsafeUnverifiedExternFfi && o.command == "compile" &&
    o.effectiveCertLevel == .replayOnly && !o.embedCert
  let extraExterns ← loadExternFfiTable o.externFfi (Xv.ExternLower.allowedIsaMask cfg.isa)
    allowUnsafeExterns
  let hasUnverifiedExtern :=
    allowUnsafeExterns && !X86.IxMP.CertBlobs.isCertifiedBuiltInTable extraExterns
  let unsafeBanner : Array String :=
    if hasUnverifiedExtern then #["[UNVERIFIED EXTERN-FFI — NOT GROUNDED]"] else #[]
  let externTable := effectiveExternTable cfg.isa extraExterns
  let addrNames := extractAddrNamesOfEnv inp.env
  if o.dumps.contains "natcells" then
    IO.println (← phase .declined (lift fun _ => Recheck.NatCells.dumpCells cfg inp o.packedExports))
  if o.stream then
    let defaultStream : X86.Exe.StreamShell.StreamLayout := {}
    let streamLayout : X86.Exe.StreamShell.StreamLayout :=
      { stack := o.layout.stack
        region := o.layout.region
        maxInput := o.maxInput.getD defaultStream.maxInput }
    let isFastStreamUncert := o.command == "compile" && o.effectiveCertLevel == .replayOnly &&
      o.opt && o.cert.isNone && o.emitCert.isNone && o.noEmbedCert
    if isFastStreamUncert then
      unless (inp.kernel.rd.assertsMap inp.program).toList.isEmpty do
        failure .declined { stage := .rt, code := "assert.route",
                            message := "uncertified DR3 stream staging route checks no definition \
            assertions (@[no_rc], @[no_alloc], @[in_place], @[unboxed]); omit --no-embed-cert \
            to run certified stream replay with assertion checking" }
      let (art, rootFn) ← phase .declined (lift fun _ => withRetry cfg fun cfg =>
        RcReplay.produceCellsStreamUncert cfg inp)
      let mut outputs : Array Output := #[]
      if let some f := o.out then outputs := outputs.push { path := f, bytes := art.object }
      if let some f := o.exe then
        let eb ← phase .declined (lift fun _ =>
          RcReplay.buildCellsStreamExeBytes art rootFn streamLayout)
        outputs := outputs.push { path := f, bytes := eb, executable := true }
      return { outputs, stdout := unsafeBanner ++ #["certification: none (uncertified DR3 stream staging route; \
        no certificate, no replay)", requiresLine art.backend.program] }
    let certBytes? ← match o.cert with
      | some f => some <$> phase .usage (readBin f)
      | none => pure none
    let failKind := if o.cert.isSome then Outcome.rejected else Outcome.declined
    let (certBytes, art, rootFn, isOpt) ← phase failKind (lift fun _ => do
      match certBytes? with
      | some cb =>
        let lib ← NatLib.prepare inp
        let cfg' := Recheck.NatCells.cellsConfig cfg lib.input
        let (isOpt, art, rootFn) ← match Recheck.Codec.cellsRouteOf? cb with
          | some .cells =>
            let c ← RcReplay.CellsCert.ofBytes cb
            let (art, rootFn) ← RcReplay.runCellsStreamPrepared cfg' lib c
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd art c
            pure (false, art, rootFn)
          | some .cellsOpt =>
            let c ← RcReplay.CellsOptCert.ofBytes cb
            let (art, rootFn) ← RcReplay.runOptCellsStreamPrepared cfg' lib c
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd art c
            pure (true, art, rootFn)
          | none => throw { stage := .cert, code := "cert.parse",
                            message := "not a counted-cells certificate file" }
        pure (cb, art, rootFn, isOpt)
      | none =>
        if o.opt then
          withRetry cfg fun cfgAttempt => do
            let (lib, c, art, rootFn) ← RcReplay.produceOptCellsStreamPrepared cfgAttempt inp
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd art c
            pure (c.toBytes, art, rootFn, true)
        else
          withRetry cfg fun cfgAttempt => do
            let (lib, c, art, rootFn) ← RcReplay.produceCellsStreamPrepared cfgAttempt inp
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd art c
            pure (c.toBytes, art, rootFn, false))
    let mut outputs : Array Output := #[]
    if let some f := o.emitCert then outputs := outputs.push { path := f, bytes := certBytes }
    if let some f := o.out then outputs := outputs.push { path := f, bytes := art.object }
    if let some f := o.exe then
      let eb ← phase failKind (lift fun _ =>
        RcReplay.buildCellsStreamExeBytes art rootFn streamLayout)
      outputs := outputs.push { path := f, bytes := eb, executable := true }
    let routeName := if isOpt then "cells-opt" else "cells"
    let certLine :=
      if o.command == "check-cert" then
        s!"certification: replay-only (counted-cells {routeName} stream certificate verified)"
      else
        s!"certification: replay-only (counted-cells {routeName} stream replay verified)"
    return { outputs, stdout := unsafeBanner ++ #[certLine, requiresLine art.backend.program] }
  let isFastUncert := o.command == "compile" && o.effectiveCertLevel == .replayOnly &&
    o.opt && !o.stdin && o.cert.isNone && o.emitCert.isNone && (o.exe.isNone || !o.embedCert)
  if isFastUncert then
    unless (inp.kernel.rd.assertsMap inp.program).toList.isEmpty do
      failure .declined { stage := .rt, code := "assert.route",
                          message := "uncertified staging route checks no definition \
          assertions (@[no_rc], @[no_alloc], @[in_place], @[unboxed]); omit --no-embed-cert \
          or pass --emit-cert / --grounded to check assertions" }
    let workers := min (limits.workers.getD 1) Incremental.PerFunc.maxWorkers
    let (p, cacheStats?) ← match cacheCfg? with
      | some cacheCfg =>
          let (prod, st) ← phase .declined (withRetry cfg fun cfg =>
            Incremental.NatCellsCached.produceObjectCached cfg inp (some cacheCfg) o.packedExports
              workers externTable addrNames o.stats)
          pure (prod, some st)
      | none =>
          let (prod, st) ← phase .declined (withRetry cfg fun cfg =>
            Incremental.NatCellsCached.produceObjectCached cfg inp none o.packedExports
              workers externTable addrNames o.stats)
          pure (prod, if o.stats then some st else none)
    let mut outputs : Array Output := #[]
    let mut stdout : Array String := unsafeBanner ++ #["certification: none (uncertified staging route; \
      no certificate, no replay)"]
    if let some f := o.out then
      if o.ixosFuel || o.ixosSlab then
        let prov := cfg.provenance.getD
          (.ixir1Policy ((inp.program.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
        let iopts : X86.FuelSafepoint.IxosInstrumentOpts :=
          { enableFuel := o.ixosFuel, enableSlab := o.ixosSlab }
        let (fuelBytes, stats) ← phase .declined (lift fun _ =>
          (X86.FuelSafepoint.instrumentObjectWith iopts p.backend prov).mapError (cliErr "cli.ixosFuel"))
        outputs := outputs.push { path := f, bytes := fuelBytes }
        if o.ixosFuel then
          stdout := stdout.push
            s!"ixos-fuel: instrumented {stats.safepoints} safepoints (ixos_yield, cost min={stats.minCost} max={stats.maxCost})"
        if o.ixosSlab then
          stdout := stdout.push
            s!"ixos-slab: instrumented {stats.slabSites} multi-slab refill sites (ixos_slab_alloc)"
      else
        outputs := outputs.push { path := f, bytes := p.backend.object }
    if let some f := o.exe then
      let bytes ← phase .declined (lift fun _ => Recheck.NatCells.buildExe p o.layout)
      outputs := outputs.push { path := f, bytes, executable := true }
    stdout := stdout.push (requiresLine p.backend.program)
    if o.stats then
      stdout := stdout.push s!"ingress: {ingressMs} ms (consts={inp.program.size})"
      if let some st := cacheStats? then
        stdout := stdout ++ st.renderLines
    return { outputs, stdout }
  let certBytes? ← match o.cert with
    | some f => some <$> phase .usage (readBin f)
    | none => pure none
  let failKind := if o.cert.isSome then Outcome.rejected else Outcome.declined
  let workers := min (limits.workers.getD 1) Incremental.PerFunc.maxWorkers
  let (certBytesForCore?, certCacheStats?) ←
    if certBytes?.isNone && o.command == "compile" && !o.stdin &&
        (cacheCfg?.isSome || workers > 1) then
      let groundedExe :=
        o.command == "compile" && o.effectiveCertLevel == .grounded && o.embedCert && o.exe.isSome
      let cfgStart :=
        if groundedExe then
          { Config.forInput { names := certRoots } inp with
            isa := some (o.isa.getD .base), requireIsa := o.isa }
        else cfg
      let (cb, st) ← phase .declined (withRetry cfgStart fun cfgAttempt =>
        produceCellsCertBytesCached o cfgAttempt inp cacheCfg? workers
          externTable addrNames)
      pure (some cb, if cacheCfg?.isSome || o.stats then some st else none)
    else
      pure (certBytes?, none)
  let (certBytes, art, exeBytes?, isOpt, claim?, abi?, directStatus?) ← phase failKind (lift fun _ =>
    compileCellsCertifiedCore o cfg inp certBytesForCore? bytes eqBytes certRoots limits externTable)
  let mut outputs : Array Output := #[]
  let mut ixosLines : Array String := #[]
  if let some f := o.emitCert then outputs := outputs.push { path := f, bytes := certBytes }
  if let some f := o.out then
    if o.ixosFuel || o.ixosSlab then
      let prov := if isOpt then RcReplay.cellsOptProvenance cfg art.front
        else RcReplay.cellsProvenance cfg art.front
      let iopts : X86.FuelSafepoint.IxosInstrumentOpts :=
        { enableFuel := o.ixosFuel, enableSlab := o.ixosSlab }
      let (fuelBytes, stats) ← phase .declined (lift fun _ =>
        (X86.FuelSafepoint.instrumentObjectWith iopts art.backend prov).mapError (cliErr "cli.ixosFuel"))
      outputs := outputs.push { path := f, bytes := fuelBytes }
      if o.ixosFuel then
        ixosLines := ixosLines.push
          s!"ixos-fuel: instrumented {stats.safepoints} safepoints (ixos_yield, cost min={stats.minCost} max={stats.maxCost})"
      if o.ixosSlab then
        ixosLines := ixosLines.push
          s!"ixos-slab: instrumented {stats.slabSites} multi-slab refill sites (ixos_slab_alloc)"
    else
      outputs := outputs.push { path := f, bytes := art.object }
  if let (some f, some eb) := (o.exe, exeBytes?) then
    outputs := outputs.push { path := f, bytes := eb, executable := true }
  let routeName := if isOpt then "cells-opt" else "cells"
  let kindTag := if o.stdin then " stdin" else ""
  let mut stdout : Array String := unsafeBanner
  if let some cl := claim? then stdout := stdout.push (claimLine cl)
  if let some abi := abi? then stdout := stdout ++ abiLines abi
  let certLine :=
    if o.command == "check-cert" then
      s!"certification: replay-only (counted-cells {routeName}{kindTag} certificate verified)"
    else if o.exe.isSome && o.embedCert && o.effectiveCertLevel == .grounded then
      let modeTag := if o.isa == some .avx512 then "mode 0x04" else "mode 0x03"
      s!"certification: grounded (counted-cells {routeName}{kindTag}; {modeTag} .ix.cert self-verified)"
    else if o.exe.isSome && o.embedCert then
      s!"certification: replay-only (counted-cells {routeName}{kindTag}; .ix.cert trailer self-verified)"
    else if let some ds := directStatus? then
      ds
    else
      s!"certification: replay-only (counted-cells {routeName}{kindTag} replay verified)"
  stdout := stdout.push certLine
  stdout := stdout ++ ixosLines
  if o.command == "check-cert" then
    stdout := stdout.push
      "warning: check-cert --nat-cells is replay-only (skips grounding, checkSeedClosure, \
        checkCanonicalRelevance, and NatLib gates); for grounded verification run: \
        ixcc verify-exe FILE --expect-target ADDR --expect-env ADDR"
  stdout := stdout.push (requiresLine art.backend.program)
  if o.stats then
    if let some st := certCacheStats? then
      stdout := stdout ++ st.renderLines
  return { outputs, stdout }

/-- Dispatch a parsed core `Command` to its plan builder. -/
def dispatchPlan (o : Options) (limits : Ix.Kernel.Admission.Limits) : ExceptT Failure IO Plan :=
  match Command.ofString? o.command with
  | some .verifyExe => verifyPlan o limits
  | some .compile | some .checkCert => compilePlan o limits
  | none => failure .usage (cliErr "cli.args" s!"unknown command {o.command}")

/-- Raw header for `ixcc --ixon` reports, matching `Ix.Diagnostics.ToolReportKind.ixccCompileReport`
(`[0xE9, 0x0F, 0x00, 0x06, 0x04]`). Emitted inline so `IxCC` remains zero-Mathlib and independent
of `Ix`. -/
def ixccCompileReportHeader : ByteArray :=
  ⟨#[0xE9, 0x0F, 0x00, 0x06, 0x04]⟩

private def reportPushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  (((buf.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def reportPushStr (buf : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  let capped := if bs.size ≤ 4096 then bs else bs.extract 0 4096
  (reportPushU32LE buf (UInt32.ofNat capped.size)).append capped

/-- Encode an `ixcc --ixon` binary report using `[0xE9, 0x0F, 0x00, 0x06, 0x04]`
(`Ix.Diagnostics.ToolReportKind.ixccCompileReport`). Zero JSON. -/
def encodeIxccCompileReport (exitCode : UInt8) (command code message : String)
    (lines : Array String) : ByteArray := Id.run do
  let mut buf := ixccCompileReportHeader.push exitCode
  buf := reportPushStr buf command
  buf := reportPushStr buf code
  buf := reportPushStr buf message
  buf := reportPushU32LE buf (UInt32.ofNat lines.size)
  for line in lines do
    buf := reportPushStr buf line
  return buf

private def emitIxonReport (exitCode : UInt8) (command code message : String)
    (lines : Array String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.write (encodeIxccCompileReport exitCode command code message lines)
  stdout.flush

private def reportGetU32LE? (bs : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 ≤ bs.size then
    some <|
      bs[off]!.toUInt32 |||
      (bs[off + 1]!.toUInt32 <<< 8) |||
      (bs[off + 2]!.toUInt32 <<< 16) |||
      (bs[off + 3]!.toUInt32 <<< 24)
  else none

private def reportGetStr? (bs : ByteArray) (off : Nat) : Option (String × Nat) := do
  let len := (← reportGetU32LE? bs off).toNat
  if len > 4096 || off + 4 + len > bs.size then none
  let slice := bs.extract (off + 4) (off + 4 + len)
  let s ← String.fromUTF8? slice
  return (s, off + 4 + len)

/-- Strict header/byte-4 decoder check for `encodeIxccCompileReport` (rejects other
`ToolReportKind` tags `0x00..0x03`, legacy `0x4D`/`0x52`, wrong version, and trailing bytes). -/
def decodeIxccCompileReport? (bs : ByteArray) :
    Option (UInt8 × String × String × String × Array String) := do
  if bs.size < 6 then none
  if bs.extract 0 5 != ixccCompileReportHeader then none
  let exitCode := bs[5]!
  let (command, off1) ← reportGetStr? bs 6
  let (code, off2) ← reportGetStr? bs off1
  let (message, off3) ← reportGetStr? bs off2
  let count := (← reportGetU32LE? bs off3).toNat
  if count > 4096 then none
  let mut off := off3 + 4
  let mut lines := Array.mkEmpty count
  for _ in [0:count] do
    let (ln, nextOff) ← reportGetStr? bs off
    lines := lines.push ln
    off := nextOff
  if off != bs.size then none
  return (exitCode, command, code, message, lines)

-- Codec smoke guards live in `IxCCTests.ProdGuards` (`tests-guards`).

/-- `compile`, `check-cert`, and `verify-exe`: compute the plan, write outputs atomically,
and print stdout (or raw `[0xE9, 0x0F, 0x00, 0x06, 0x04]` `IxON` bytes when `o.ixon = true`).
A failure leaves pre-existing files untouched. -/
def executeWith (o : Options) (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    ExceptT Failure IO Unit := do
  let preExisting ← existingOutputs o
  let plan ← tryCatch (dispatchPlan o limits)
    fun f => do removeOutputs o preExisting; throw f
  commit plan.outputs.toList preExisting
  if o.ixon then
    emitIxonReport 0 o.command "ok" "" plan.stdout
  else
    for l in plan.stdout do IO.println l

/-- `executeWith`, returning its `Err` directly. -/
def execute (o : Options) (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    ExceptT Err IO Unit :=
  ExceptT.adapt Failure.err (executeWith o limits)

/-- Resolve kernel limits from flags, `IX_KERNEL_*` environment variables, and defaults. -/
def settingsOf (o : Options) : IO (Except String Ix.Kernel.Host.Resolved) :=
  Ix.Kernel.Host.resolveIO Src.KernelFront.defaultLimits fun s =>
    (o.kernel.reverse.find? (·.1 == s)).map (·.2)

/-- The kernel resource corresponding to a decline error code, if any. -/
def limitOfCode (code : String) : Option Ix.Kernel.Admission.Resource :=
  [Ix.Kernel.Admission.Resource.records, Ix.Kernel.Admission.Resource.blobs,
    Ix.Kernel.Admission.Resource.totalBytes, Ix.Kernel.Admission.Resource.recordBytes,
    Ix.Kernel.Admission.Resource.recordUnivNodes, Ix.Kernel.Admission.Resource.depth,
    Ix.Kernel.Admission.Resource.levelBudget].find?
    (kernelLimitCode · == code)

def dispatchExternalSubcommand? (cmd : String) (rest : List String) : Option (IO UInt32) :=
  match cmd with
  | "thread-exe" | "threads" | "--threads" => some (IxCC.Cli.Thread.runThreadExe rest)
  | _ => none

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] || args.isEmpty then
    IO.println usage
    return (if args.isEmpty then Outcome.usage.exitCode else 0)
  match args with
  | cmd :: rest =>
    if let some runSub := dispatchExternalSubcommand? cmd rest then
      return ← runSub
  | [] => pure ()
  match parse args with
  | .error e =>
    if args.contains "--ixon" then
      emitIxonReport Outcome.usage.exitCode.toUInt8 "" "cli.args" e #[]
    else
      IO.eprintln s!"ixcc: {e}\n{usage}"
    return Outcome.usage.exitCode
  | .ok o =>
    let preExisting ← existingOutputs o
    try
      let settings ← match ← settingsOf o with
        | .ok s => pure s
        | .error e =>
          if o.ixon then
            emitIxonReport Outcome.usage.exitCode.toUInt8 o.command "cli.limits" e #[]
          else
            IO.eprintln s!"ixcc: {e}\n{usage}"
          return Outcome.usage.exitCode
      if let some h := Ix.Kernel.Host.header settings then
        unless o.ixon do IO.eprintln s!"ixcc: {h}"
      match ← (executeWith o settings.limits).run with
      | .ok () => return 0
      | .error f =>
        match limitOfCode f.err.code with
        | some r =>
          let rc := Ix.Kernel.Host.exitDeclined
          if o.ixon then
            emitIxonReport rc.toUInt8 o.command f.err.code f.err.render
              #[Ix.Kernel.Host.declineMessage settings r]
          else
            IO.eprintln s!"ixcc: {f.err.render}"
            IO.eprintln s!"ixcc: {Ix.Kernel.Host.declineMessage settings r}"
          return rc
        | none =>
          if o.ixon then
            emitIxonReport f.outcome.exitCode.toUInt8 o.command f.err.code f.err.render #[]
          else
            IO.eprintln s!"ixcc: {f.err.render}"
          return f.outcome.exitCode
    catch e =>
      if o.ixon then
        try emitIxonReport Outcome.internal.exitCode.toUInt8 o.command "rt.internal" s!"{e}" #[]
        catch _ => pure ()
      else
        try IO.eprintln s!"ixcc: internal error: {e}" catch _ => pure ()
      removeOutputs o preExisting
      return Outcome.internal.exitCode

end IxCC.Cli

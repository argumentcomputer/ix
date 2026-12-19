import IxCC.Recheck
import IxCC.Recheck.Bytes
import IxCC.Recheck.Rc.BytesReplay
import IxCC.Recheck.OptReplayCore

import IxCC.Recheck.Split.BackHalf
import IxCC.Compile
import IxCC.Compile.WordArgs
import IxCC.Exe.CertShapedW
import IxCC.Recheck.Rc.Produce
import IxCC.Src.AutoHints
import IxCC.Anf.Print
import IxCC.Fir.Print
import IxCC.Cfg.Print
import IxCC.Lir.Print
import IxCC.Lir.Opt.Audit
import IxCC.Xv.Print
import IxCC.Exe
import IxCC.Exe.Cert
import IxCC.VerifySound
import IxCC.Exe.CertShaped
import IxCC.Exe.Isa
import IxCC.Exe.CertGrounded

import IxCC.Cli.Thread
import IxCC.X86.Ct.Check
import IxCC.Recheck.NatCells
import IxCC.Recheck.Rc.CellsProduce
import IxCC.Recheck.Codec.CellsCertFile
import IxCC.Exe.Cert.CellsCheck
import IxCC.Exe.Cert.CellsGrounded
import IxCC.Compile.CellsDirect
import IxCC.Recheck.Rc.CellsAsserts
import IxCK.Host.Limits

/-! # The `ixcc` command line

```text
ixcc compile CLOSURE.ixe [--equations EQ.json] [--root NAME|ADDR|NAME=ADDR]... -o OUT.o
    [--rc auto|on|off] [--no-opt] [--experimental [--split-recheck] [--check-ct]] [--nat-cells]
    [--certified|--grounded|--shape-only|--strict-shape|--uncertified|--replay-only]
    [--cert FILE] [--emit-cert FILE] [--signatures FILE] [--dump-ir LEVEL]... [--stats]
    [--exe FILE [--no-embed-cert | --cert-mode 01|02] [--machine|--stdin] [--stack BYTES] [--region BYTES]]
ixcc check-cert CLOSURE.ixe [--equations EQ.json] [--root NAME|ADDR|NAME=ADDR]... --cert FILE
    [--experimental [--split-recheck] [--check-ct]] [--stdin]
    [-o OUT.o] [--signatures FILE] [--stats]
ixcc verify-exe FILE [--closure CLOSURE.ixe] [--equations EQ.json]
    [--certified|--grounded|--shape-only|--strict-shape|--uncertified|--replay-only]
    [--expect-target ADDR] [--expect-env ADDR] [--stats]
```

**Production defaults.** `ixcc compile` defaults to `--rc auto` (certified zero-RC when heap-free,
certified plain-RC, never weakening written contracts
or `assert.*`) and certified validated LIR SSA optimization (`opt = true`, `OptReplay`, producing
`"ixcc/opt-cert/1"` or `"ixcc/rc-opt-cert/1"`). Pass `--no-opt` to disable LIR optimization for
unoptimized baseline builds or direct pure-compiler comparison (`--opt` is also accepted as an
explicit idempotent flag).

**Certification levels** (`Options.effectiveCertLevel`, recorded in `.ix.cert` trailers):
`--grounded`/`--certified` (replay, HOOK (a) shape, HOOK (b) kernel-meaning grounding),
`--shape-only`/`--strict-shape` (replay and shape; grounding not run) and
`--uncertified`/`--replay-only` (replay only). Without a level flag, both `compile` and
`verify-exe` enforce `--grounded`, and the level is never lowered on the run's own initiative:
a build or an executable the grounded check does not cover is refused, nothing is written, and
the refusal names the explicit flag that would accept a weaker certificate (`levelHint`):
`--shape-only` for `--machine`, several roots, and a root the shape check accepts and grounding
refuses (for example a result type grounding does not cover); `--replay-only` for a root the
shape check refuses (a result type HOOK (a) does not type). A data root of `Nat`s on plain RC
that the data-result gate grounds is grounded, not a weaker level. `verify-exe` reports the level
an executable records and never verifies below the level asked for; a shaped or replay-only executable needs `--shape-only` or `--replay-only`.

The grounded level is trap-free: a root it accepts never traps. On the scalar shape route the shape
check gives it; on the trap-allowing shape route (an array or standard-input root) the grounding
also runs the trap-free decisions (`trapFree.lets`, `.arrayLt`, `.emptyRec`, `.emptyCases`,
`.blob`) on the kernel's acceptance of the closure with the in-range record
`IxCC.Correct.arrayLtRecord` added, and a root they refuse is refused by name
(`IxCC.Correct.neverTraps_of_verifyExeBytesGroundedAT`, `…GroundedBytes`). A program that can
trap is shaped at most (`--shape-only`).

**The pure-compiler path (`defaultPlan?`).** `ixcc compile CLOSURE.ixe --no-opt [--root R]` with no
`--equations` sidecar and no `--cert`, naming one root, is an IO wrapper around
`IxCC.Compile.compile`: it reads the closure, resolves `--root` (`NAME`, `<64-hex>`,
`NAME=<64-hex>`, or the default `entry`/`main`) to an address and a name, and calls `Compile.check`
then, when `--exe` is given, `Compile.build`, with the options `--rc`, `--machine`,
`--stack`/`--region`, the kernel's limits and the root's name. Everything it writes is what they
return (`-o` the checked artifact's object, `--exe` the executable, `--emit-cert` the certificate
file, `--embed-cert` that executable with the trailer made from the returned claim), so the command
line under `--no-opt` and `Compile.compile` agree byte for byte by construction. The hints are
derived inside `compile`, the seed-closure check runs on every compile, and a program that selects
zero RC and whose contract recheck refuses is rejected (exit 3), never compiled as immortal.
Without `--exe` only `check` runs. Certified optimization (`opt = true`, the default), several
`--root`s, a sidecar, or a given certificate take the certified CLI paths below.

`compile` runs ingress, `produce` and `Recheck.run` and writes the ELF
object: `cx_<root>` for each root (the sidecar's names; every sidecar root
when no `--root` is given) and `cx_init` (`IxCC.X86.Driver` models how they are
called; `--exe` writes an executable that calls them). With `--cert`, the
given certificate replaces `produce`'s (so the recheck needs nothing from the
producer). `check-cert` runs its verifier (`checkCert`: the file read with every
decode limit, Stage A, `Recheck.run` or `RcReplay.runUnified`) on a certificate file and
reports acceptance or the rejection. `compile` runs the same verifier on the file it
writes: the producer's certificate file, which the producer has already read back through the
same reader (`Cert.readBack`), or the given file; the object comes from that verdict, and
`--emit-cert` writes exactly that file, so a certificate `compile` writes is one `check-cert`
accepts. A certificate the producer makes past a decode limit declines the compile with the limit's
reason (`cert: cert.parse: …`; a given one past it is rejected); under `--rc auto` a plain-RC one
falls back to the immortal policy, as any plain-RC refusal does. A certificate's format fixes its RC policy, so `--rc` with `--cert` (and so with
`check-cert`) is a usage error.

`--exe FILE` also writes a standalone static Linux x86-64 executable that runs
the first root (`Exe.build`): `FILE N1 … Nk` prints the root's result on
standard output, with no C compiler, linker or C driver involved. `-o` may then
be omitted. `--stack` and `--region` set its program stack and region (8 MiB
and 64 MiB otherwise). A root outside the fragment
executables run is refused (`exe.params`, `exe.result`; `IxCC/Exe.lean`).
With `--machine` the first root is a numeric state machine
(`Exe.buildMachine`): a step `Nat → Nat → Nat` run by a generic shell that
parses and renders nothing; `FILE ARG…` runs the session the program's own
Lean code parses and renders (`exe.machine` refuses another shape).

`compile` refuses, right after ingress, a root with a relevant parameter of
function type (`rt.fnparam`, `Recheck.checkFnParams`; the parameters refused
are listed in `Recheck/Declared.lean`): a closure cannot cross a program
boundary, so no caller can pass one.

`--rc auto` (the default) follows `RcReplay.produceAuto`: zero RC when
`Own.Plain.selectRcPolicyForSrc` selects it; plain RC when it selects that and the plain-RC
certificate is produced and replayed; otherwise the immortal policy (never weakening written
contracts or `assert.*`). It prints `rc policy: …` naming the policy it compiled under, and for
the immortal fallback the reason plain RC was refused (stage, code and message: for example
`cert: own.plain: own.cert.budget: …` with the measured captured work and the limit when the
ownership certificate is past `Own.Plain.Certificate.capturedBudget`). When the closure carries definition
assertions (`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`, `@[in_place]`, `@[unboxed]`), `compile`
prints `assertions: N checked …`: the assertions of constants with a compiled function in the
target's reach, which the claim covers; assertions on constants outside that reach are listed as
not claimed. `--rc on` enforces strict plain RC (declining
programs outside its domain). `--rc off` (legacy/baseline opt-out) compiles a zero-RC-format
certificate on the immortal backend.

`--signatures FILE` writes, per root, its symbol, parameter count and the text
forms of its result type and signature (`type`, `sig`; JSON; `null` when bounded ground
first-order signature discovery does not support the result type).
`--dump-ir LEVEL` prints a level (`lam`, `anf`, `fir`,
`cfg`, `lir`, `xv`, `xl`, or `all`) to standard output (`natcells`, with
`--nat-cells` only, prints that route's representation tables and its Fir); `--stats` prints
the closure's envelope, constant root and role table address, the certified
kernel's acceptance (records and tier constants), timings, sizes and the
allocation outcomes, then each of the producer's word hints in full.

When the program reaches a pinned primitive word operation at run time without a word entry
(`Src.Table.wordHints`; it then runs the operation's reference body), `compile` prints one line
on standard error (`Src.Table.wordHintLine`: how many, the first names, and how to get the
equations that make them primitives, `Src.Table.wordEquationsAdvice`). It
changes no object, certificate or exit status; nothing is printed when there is none, or when the
certificate is read.

Ingress runs the certified kernel's acceptance of the whole closure
(`Src.KernelFront.accept`, the kernel's tiered entry; not optional): the
closure must be role-bound (`0xE5`, as `ix compile` writes it; an unbound
`0xE4` closure is refused), and a closure with any record the kernel does not
accept is refused whole, reached or not, as `ixcc: ingress: kernel: …` with the
kernel's stage and classification (an ill-typed record and any axiom but the
three standard ones, `sorryAx` among them, are declined).

**Exit statuses** (`Outcome`). A failure prints `ixcc: stage: code: message` on standard error
and exits with what kind of failure it is:

| Status | Outcome | When |
| --- | --- | --- |
| 0 | success | everything computed and written |
| 1 | declined | the program is outside what the compiler accepts: ingress (the kernel's acceptance included), the producer, a root outside the executables' fragment, a definition assertion that does not hold (`assert.*`) |
| 2 | usage error | the command line is malformed, or a file or root it names cannot be read, written or found (`cli.*`) |
| 3 | rejected | a certificate or an artifact failed a check: `check-cert`'s verifier on any certificate file (the producer's or a given one), the policy recheck and executable verifier of `--embed-cert`, `verify-exe` and its `--expect-*` |
| 4 | internal error | the compiler failed in a way that is its own fault (`rt.internal`, an uncaught exception) |
| 6 | declined by a kernel limit | below |

A step's errors take its outcome, except where the code decides (`classify`: `cli.*` usage,
`rt.internal` internal, `assert.*` declined). On the default path a refusal of `compile` is a
decline (1), except the policy recheck (`exe.cert.policy`), the seed-closure check (`kf4`) and
the certificate's relevance annotation (`relevance-canonical`), which are rejections (3)
(`compileOutcome`); `compile` checks its own producer's certificate, so a replay failure there is
a decline of the program, not a rejected input.

The kernel's acceptance runs under the
kernel's limits, IxCC's decoder caps (`Src.KernelFront.defaultLimits`) unless a flag
(`--max-records`, `--max-blobs`, `--max-total-bytes`, `--max-record-bytes`,
`--max-record-univ-nodes`, `--max-depth`, `--workers`, `--level-budget`) or its variable
(`IX_KERNEL_MAX_DEPTH` and so on; the flag wins) sets one (`Ix.Kernel.Host.resolve`): a malformed value is a usage
error, the settings not at their defaults are printed first, and a decline by one exits 6,
naming it, its value and source and how to raise it. A limit only turns an acceptance into a
decline: an object and certificate made under raised limits are the ones the defaults would
give, and a verifier under lower ones declines (exit 6), it does not reject. IxCC's own limits
(its decoder's caps, its consumer budget) are not settings yet.

**All or nothing.** A run computes everything first (the object, the executable, the
certificate file, the signatures, what it prints), then writes each file to a temporary file
beside it and renames them all into place (`commit`). A run that fails at any point after its
command line parsed creates no new output and leaves every file that already existed at an
output's path (`-o`, `--exe`, `--emit-cert`, `--signatures`) untouched: the outputs present
before the run are recorded first (`existingOutputs`), and the cleanup (`removeOutputs`) removes
only the outputs this run newly created (regular files and symbolic links only), never a
pre-existing one; so does a run whose second process (`IxCC.Cli.Main`) dies by a signal. The one
exception is a rename failing part-way through `commit`: an output renamed before it, over a
pre-existing file, keeps this run's content. A malformed command line or kernel-limit setting
(exit 2 before anything runs) touches no file. No two outputs may name the same file, and no
output may name an input (a usage error).

**Certified optimization:** certified LIR SSA optimization (`opt = true` by default; disable with
`--no-opt`) validates `Lir` SSA optimization via `OptReplay` (`"ixcc/opt-cert/1"` or
`"ixcc/rc-opt-cert/1"`, lowering `1` or `3`, pass policy `2`).

**`--exe`** embeds the `.ix.cert` certificate by default (`--embed-cert` names the default;
`--no-embed-cert` writes the bare executable, with no certificate and no end-to-end claim) and
writes the executable only once the executable verifier (`verify-exe`'s,
`Exe.Cert.verifyExeBytes`, under the same kernel limits) has accepted the bytes about to be
written and returned the claim built; the policy the claim binds comes from
`Exe.Cert.policyOfArtifact`, whose contract recheck refusing is a rejection, not a weaker label.
It prints the claim (`executable certificate verified: …`).

**`verify-exe FILE`** runs that verifier on the file and prints the claim's target, policy,
arity and sizes, then its environment root and role table; `--expect-target ADDR` and
`--expect-env ADDR` (64 hexadecimal digits) reject (exit 3) an executable whose claim names
another target or environment root, so "verified" can mean "a correct compile of this target in
this environment". For Modes `0x01` and `0x02`, its `--equations EQ.json` is `ix`'s sidecar, read as `compile` reads it; its
binary encoding (`Src.Hints.encode`, the form the trailer carries) must equal the embedded one,
or stands in for it when the trailer omits it (Mode `0x03` passes `extEq? := none` and reads hints from the trailer). -/

namespace IxCC.Cli

open System IxCC.Recheck

/-- Core CLI subcommands handled by `parse` and `dispatchPlan`.
Self-contained auxiliary subcommands plug into `dispatchExternalSubcommand?`. -/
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

/-- Reference-counting compilation mode (`--rc auto|on|off`). -/
inductive RcMode where
  /-- Legacy/baseline immortal bump heap (nothing freed). -/
  | off
  /-- Strict plain reference counting; declines outside domain. -/
  | on
  /-- Default: zero-RC when heap-free, plain-RC everywhere in domain, immortal fallback
  only when no written contracts or `assert.*` constraints would be weakened. -/
  | auto
  deriving DecidableEq, Repr, Inhabited

namespace RcMode

def parse : String → Option RcMode
  | "off" => some .off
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
  /-- `--rc`: reference-counting mode (`auto` default, `on` strict, `off` legacy/baseline). -/
  rc : RcMode := .auto
  rcExplicit : Bool := false
  /-- Certified validated LIR SSA optimization (`OptReplay`, `"ixcc/opt-cert/1"` or
  `"ixcc/rc-opt-cert/1"`), enabled by default on `compile`; disable with `--no-opt`. -/
  opt : Bool := true
  optExplicit : Bool := false
  /-- `--split-recheck`: run the certified per-function split back-half rechecker
  (`IxCC.Recheck.Split`) when verifying certificates on `compile` or `check-cert`. -/
  splitRecheck : Bool := false
  /-- `--check-ct`: run the x86-64 constant-time taint & information-flow checker
  (`IxCC.X86.Ct.ctVerifyBytes`) on every compiled root export. -/
  checkCt : Bool := false
  /-- `--experimental`: allow `--split-recheck` and `--check-ct`, whose results are advisory
  (bound to no claim, certificate or trailer). -/
  experimental : Bool := false

  /-- `--nat-cells`: counted-cells big-`Nat` route (naturals from `2^63` on as leaf cells; slow
  paths call the `Nat` library entries the closure proves via `Recheck.NatLib`). Ships grounded
  Mode `0x03` self-verified `.ix.cert` executables by default, refuses `--shape-only`, and reserves
  uncertified staging (`Recheck.NatCells.produceObject`, no certificate/replay) for bare
  `--replay-only` without `--emit-cert`/`--embed-cert`. -/
  natCells : Bool := false

  /-- `verify-exe --expect-target ADDR`: the target the claim must name. -/
  expectTarget : Option Ixon.Address := none
  /-- `verify-exe --expect-env ADDR`: the environment root the claim must name. -/
  expectEnv : Option Ixon.Address := none
  /-- `--exe FILE`: also write a standalone executable of the first root. -/
  exe : Option FilePath := none
  /-- Package a hardened `.ix.cert` trailer into `--exe`: the default for `compile --exe`
  (`--embed-cert` names it), off under `--no-embed-cert`. Set by `validateClosureOptions`. -/
  embedCert : Bool := false
  /-- `--no-embed-cert`: write the trailer-less executable, which carries no certificate and no
  end-to-end claim. -/
  noEmbedCert : Bool := false
  /-- `--cert-mode 01|02`: `.ix.cert` packaging mode (`0x01` replay, default;
  `0x02` replay-backed envelope with `CertMode02Payload`, no succinct proof yet). -/
  certMode : UInt8 := X86.Exe.Cert.modeRecheck
  certModeExplicit : Bool := false
  /-- Executable path for `ixcc verify-exe FILE`. -/
  verifyExe : Option FilePath := none
  /-- The executable's stack and region (`--stack`, `--region`, in bytes). -/
  layout : X86.Exe.Layout := {}
  layoutGiven : Bool := false
  /-- `--machine`: the executable runs a numeric state machine (`Exe.buildMachine`). -/
  machine : Bool := false
  /-- `--stdin`: the root takes one `ByteArray`, the whole of standard input (`Exe.buildBytes`). -/
  stdin : Bool := false
  /-- Certification level enforced by `compile` and `verify-exe` (default `.grounded` for both):
  - `.grounded` (`--certified` / `--grounded`, default): replay + HOOK (a) shape + HOOK (b)
    kernel-meaning grounding (`Compile.compileCertifiedGrounded` / `Exe.Cert.verifyExeBytesGrounded`).
  - `.shaped` (`--shape-only` / `--strict-shape`): replay + HOOK (a) shape only (`CompiledSound`,
    no stuck-source escape; grounding not run).
  - `.replayOnly` (`--uncertified` / `--replay-only`): mandatory certificate replay only
    (neither shape nor grounding enforced; required for loops outside shape). -/
  certLevel : X86.Exe.Cert.CertLevel := .grounded
  certLevelExplicit : Bool := false
  /-- `--isa base|modern|avx512`: the selection profile, threaded through the producer and the
  replay, and a requirement every verified artifact must meet; `none` (not given) selects for the
  base profile and requires nothing. -/
  isa : Option Xv.Select.IsaTarget := none
  /-- The kernel-limit flags as given, in order (`settingsOf`). -/
  kernel : List (Ix.Kernel.Host.Setting × String) := []
  deriving Inhabited

def usage : String :=
  "\n".intercalate [
    "usage:",
    "  ixcc compile CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... -o OUT.o",
    "      [--rc auto|on|off] [--no-opt] [--experimental [--split-recheck] [--check-ct]] [--nat-cells]",
    "      [--certified|--grounded|--shape-only|--strict-shape|--uncertified|--replay-only] [--isa base|modern|avx512]",
    "      [--cert FILE] [--emit-cert FILE] [--signatures FILE] [--dump-ir LEVEL]... [--stats]",
    "      [--exe FILE [--no-embed-cert | --cert-mode 01|02] [--machine|--stdin] [--stack BYTES] [--region BYTES]]",
    "  ixcc check-cert CLOSURE.ixe [--root NAME|ADDR|NAME=ADDR]... --cert FILE",
    "      [--experimental [--split-recheck] [--check-ct]] [--stdin]",
    "      [--isa base|modern|avx512]",
    "      [-o OUT.o] [--signatures FILE] [--stats]",
    "  ixcc verify-exe FILE [--closure CLOSURE.ixe]",
    "      [--certified|--grounded|--shape-only|--strict-shape|--uncertified|--replay-only]",
    "      [--expect-target ADDR] [--expect-env ADDR] [--isa base|modern|avx512] [--stats]",
    "dump levels: lam anf fir cfg lir xv xl all; natcells (with --nat-cells only)",
    "defaults: --rc auto (certified zero-RC/plain-RC; --rc on strict, --rc off legacy immortal)",
    "      and certified validated Lir SSA optimization enabled (OptReplay, ixcc/opt-cert/1 or",
    "      ixcc/rc-opt-cert/1; pass --no-opt for unoptimized baseline, --opt is accepted);",
    "certification levels (compile and verify-exe; recorded in .ix.cert trailers):",
    "  --certified / --grounded: replay + HOOK (a) shape + HOOK (b) kernel-meaning Tier1/Tier2",
    "      grounding (fail-closed; refuses --machine, several roots, and ungrounded",
    "      programs); the default for compile and verify-exe, never lowered without a flag: what",
    "      it does not cover is refused, naming --shape-only or --replay-only to accept less;",
    "  --shape-only / --strict-shape: replay + HOOK (a) shape only (eliminates the stuck-source escape;",
    "      grounding not run — kernel meaning not established);",
    "  --uncertified / --replay-only: mandatory certificate replay only (neither shape nor grounding",
    "      enforced; stuck-source escape present; required for loops outside shape);",
    "  --nat-cells (grounded Mode 0x03 by default; --cert-mode accepts 01|02 only): counted-cells",
    "      big-Nat route; naturals from 2^63 on as leaf cells; ships self-verified Mode 0x03",
    "      .ix.cert executables by default; refuses --shape-only and --isa avx512 --exe",
    "      --embed-cert; bare --replay-only (without --emit-cert/--embed-cert) uses the",
    "      uncertified staging route (no certificate, no replay; refuses definition assertions);",
    "      check-cert --nat-cells is replay-only; slow paths call the Nat library entries the",
    "      closure proves (natlib.missing otherwise);",
    "--split-recheck and --check-ct are experimental and need --experimental; their results are",
    "      advisory and not covered by the certificate, the claim or the .ix.cert trailer:",
    "  --split-recheck replays the back half per function (Recheck.Split) instead of monolithically;",
    "  --check-ct runs the constant-time taint checker on the compiled object's root exports (X86.Ct;",
    "      not the executable's shell, not re-run by verify-exe, ISA not bound);",
    "--isa base|modern|avx512 selects x86_64-base (default), x86_64-modern (Broadwell+/Zen 1+:",
    "      BMI2/ADX/AVX2/AES-NI/PCLMULQDQ), or x86_64-avx512 (Ice Lake+/Zen 4+) and refuses a",
    "      certificate whose replayed program runs an instruction outside the profile; routes that do",
    "      not select for a profile (plain RC without --opt, --stdin) are refused past an explicit",
    "      --isa base, noted on standard error by default; --isa avx512 --exe needs",
    "      --no-embed-cert; every command reports the profile the replayed program requires",
    "      (requires: x86_64-base, x86_64-modern, or x86_64-avx512); verify-exe --isa refuses more;",
    "thread-exe is not available (worker objects are not certificate-replayed);",

    "--exe embeds the .ix.cert certificate by default (--embed-cert names the default): it records the",
    "      certification level and writes the executable only once verify-exe's verifier accepts its",
    "      bytes at that level; --no-embed-cert writes the bare executable, with no certificate and no",
    "      end-to-end claim; verify-exe refuses downgrades below",
    "      the requested or embedded level; --expect-target/--expect-env ADDR (64 hex digits) reject another",
    "outputs (-o, --exe, --emit-cert, --signatures) are written together once everything is computed;",
    "      a failed run writes none, removes only the files it newly created, and leaves",
    "      pre-existing files untouched",
    "kernel limits (compile, check-cert, verify-exe): --max-records N --max-blobs N --max-total-bytes N",
    "      --max-record-bytes N --max-record-univ-nodes N --max-depth N --workers N --level-budget N",
    "      (else IX_KERNEL_MAX_RECORDS, ..., IX_KERNEL_LEVEL_BUDGET); a decline by one exits 6",
    "exit status: 0 success, 1 declined (the program is outside what the compiler accepts),",
    "      2 usage error (a malformed command line, or a file or root it names that cannot be used),",
    "      3 rejected (a certificate or an artifact failed a check), 4 internal error,",
    "      6 declined by a kernel limit",
    "IXCC_REEXEC=0: do not re-run on a larger stack (the caller sets LEAN_STACK_SIZE_KB)"]

def dumpLevels : List String := ["lam", "anf", "fir", "cfg", "lir", "xv", "xl"]

/-- The certification level a run enforces: the explicit level flag when one is given, otherwise
`.grounded`, for `compile` and `verify-exe` alike. The level is never lowered without a flag: a
build the level does not cover is refused (`levelHint` names the flag that asks for less), and
`verify-exe` never verifies below it (`Exe.Cert.verifyExeBytesCertified`). -/
def Options.effectiveCertLevel (o : Options) : X86.Exe.Cert.CertLevel :=
  if o.certLevelExplicit then o.certLevel else .grounded

/-- A refusal by the grounding check's own result-type verdict: `resTy` found no constant at the
end of root 0's declared type (`resultType`, reported under `ground.tier1`), as for a root whose
result is a pair, a tuple or a list. -/
def groundResultTypeRefusal (e : Err) : Bool :=
  e.code == "ground.tier1" && e.message.startsWith "resultType:"

/-- The sentence a grounded-level refusal ends with when the shape check alone may accept. -/
def shapeOnlyHint : String := "pass --shape-only to accept a shape-checked certificate"

/-- The sentence a shape-check refusal ends with. -/
def replayOnlyHint : String := "pass --replay-only to accept a replay-only certificate"

/-- A refusal by the array grounding check (`ground.tier1` on the trap-allowing route) of root 0's
result type: no constant ends its declared type (`resultType`), or the constant is not a field-less
enumeration (`root: rootEnums`), as for a root returning a `ByteArray` or an `Array`. -/
def groundArrayResultRefusal (e : Err) : Bool :=
  e.code == "ground.tier1" &&
    (e.message.startsWith "resultType:" || e.message.startsWith "root: rootEnums")

/-- The explicit level flag a refusal `e` by the check at `lvl` names: a shape refusal
(`shape.*`) only `--replay-only` accepts; a grounding refusal (`ground.*`) at `.grounded`
comes from a check that runs after, or instead of, the shape check, so it names `--shape-only`,
which runs the shape check alone. Refusals that no weaker level lifts name none. -/
def levelHint (lvl : X86.Exe.Cert.CertLevel) (e : Err) : Option String :=
  if lvl != .replayOnly && e.code.startsWith "shape." then some replayOnlyHint
  else if lvl == .grounded && e.code.startsWith "ground." then some shapeOnlyHint
  else none

/-- `e` with `levelHint`'s sentence appended to its message; stage and code unchanged. -/
def withLevelHint (lvl : X86.Exe.Cert.CertLevel) (e : Err) : Err :=
  match levelHint lvl e with
  | some h => { e with message := s!"{e.message}; {h}" }
  | none => e

def setCertLevel (o : Options) (lvl : X86.Exe.Cert.CertLevel) : Except String Options :=
  if o.certLevelExplicit && o.certLevel != lvl then
    throw s!"conflicting certification level flags ({o.certLevel.render} vs {lvl.render})"
  else
    pure { o with certLevel := lvl, certLevelExplicit := true }

def parseRest (o : Options) : List String → Except String Options
  | [] =>
    pure { o with roots := o.roots.reverse, dumps := o.dumps.reverse, kernel := o.kernel.reverse }
  | "--closure" :: f :: rest => parseRest { o with closure := some f } rest
  | "--root" :: n :: rest => parseRest { o with roots := n :: o.roots } rest
  | "-o" :: f :: rest => parseRest { o with out := some f } rest
  | "--rc" :: m :: rest =>
    match RcMode.parse m with
    | some mode => parseRest { o with rc := mode, rcExplicit := true } rest
    | none => throw s!"unknown --rc mode {m}"
  | "--opt" :: rest => parseRest { o with opt := true, optExplicit := true } rest
  | "--no-opt" :: rest => parseRest { o with opt := false, optExplicit := true } rest
  | "--split-recheck" :: rest => parseRest { o with splitRecheck := true } rest
  | "--check-ct" :: rest => parseRest { o with checkCt := true } rest
  | "--experimental" :: rest => parseRest { o with experimental := true } rest
  | "--certified" :: rest =>
    match setCertLevel o .grounded with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--grounded" :: rest =>
    match setCertLevel o .grounded with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--shape-only" :: rest =>
    match setCertLevel o .shaped with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--strict-shape" :: rest =>
    match setCertLevel o .shaped with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--uncertified" :: rest =>
    match setCertLevel o .replayOnly with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--replay-only" :: rest =>
    match setCertLevel o .replayOnly with
    | .ok o' => parseRest o' rest
    | .error e => throw e
  | "--nat-cells" :: rest => parseRest { o with natCells := true } rest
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
    if l == "all" then parseRest { o with dumps := dumpLevels.reverse ++ o.dumps } rest
    else if dumpLevels.contains l then parseRest { o with dumps := l :: o.dumps } rest
    else if l == "natcells" then parseRest { o with dumps := l :: o.dumps } rest
    else throw s!"unknown IR level {l}"
  | "--stats" :: rest => parseRest { o with stats := true } rest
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
  | "--cert-mode" :: m :: rest =>
    match m with
    | "01" | "1" | "0x01" =>
      parseRest { o with certMode := X86.Exe.Cert.modeRecheck, certModeExplicit := true } rest
    | "02" | "2" | "0x02" =>
      parseRest { o with certMode := X86.Exe.Cert.modeSuccinct, certModeExplicit := true } rest
    | _ => throw s!"--cert-mode takes 01 or 02, not {m}"
  | "--machine" :: rest => parseRest { o with machine := true } rest
  | "--stdin" :: rest => parseRest { o with stdin := true } rest
  | "--isa" :: t :: rest =>
    match t with
    | "base" => parseRest { o with isa := some .base } rest
    | "modern" => parseRest { o with isa := some .modern } rest
    | "avx512" => parseRest { o with isa := some .avx512 } rest
    | _ => throw s!"--isa takes base, modern, or avx512, not {t}"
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
def Options.outputs (o : Options) : List FilePath := [o.out, o.exe, o.emitCert, o.signatures].filterMap id

/-- The files a run reads, as given. -/
def Options.inputs (o : Options) : List FilePath :=
  [o.closure, o.cert].filterMap id

/-- A path as written, without its `.` components and repeated separators: two outputs, or an
output and an input, that name the same file this way are refused. -/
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
  if o.machine && o.exe.isNone then throw "--machine applies to --exe"
  if o.stdin && cmd != .checkCert && o.exe.isNone then throw "--stdin applies to --exe (or check-cert)"
  if o.stdin && o.machine then throw "cannot combine --stdin with --machine"

  if o.stdin && o.splitRecheck then throw "cannot combine --stdin with --split-recheck"
  if (o.splitRecheck || o.checkCt) && !o.experimental then
    throw "--split-recheck and --check-ct are experimental (advisory, not covered by the certificate); pass --experimental"
  if o.experimental && !(o.splitRecheck || o.checkCt) then
    throw "--experimental applies to --split-recheck or --check-ct"
  if o.embedCert && o.noEmbedCert then throw "cannot combine --embed-cert with --no-embed-cert"
  if (o.embedCert || o.noEmbedCert) && (cmd != Command.compile || o.exe.isNone) then
    throw "--embed-cert and --no-embed-cert apply to compile --exe"
  let o := { o with embedCert := cmd == Command.compile && o.exe.isSome && !o.noEmbedCert }
  if o.certModeExplicit && !o.embedCert then
    throw "--cert-mode applies to an executable with a certificate (not --no-embed-cert)"
  if o.optExplicit && cmd == .checkCert then throw "--opt and --no-opt apply only to compile"
  if o.optExplicit && o.cert.isSome then throw "cannot combine --opt/--no-opt with --cert"
  if o.certLevelExplicit && cmd == .checkCert then
    throw "--certified, --shape-only, and --uncertified apply to compile and verify-exe"
  let lvl := o.effectiveCertLevel

  if o.natCells && cmd != .compile && cmd != .checkCert then
    throw "--nat-cells applies only to compile, check-cert, and verify-exe"
  if o.natCells && cmd == .compile then
    if lvl == .shaped then
      throw "shape-only mode refuses --nat-cells (pass --grounded with -o or --exe --embed-cert, or --replay-only)"
    if lvl == .grounded && o.exe.isSome && !o.embedCert then
      throw "grounded mode for --nat-cells --exe requires --embed-cert \
        (or pass --replay-only)"
  if o.natCells && (o.signatures.isSome || o.dumps.any (· != "natcells") ||
      o.machine || o.stats || (o.rcExplicit && o.rc == .off) || o.certModeExplicit) then
    throw "--nat-cells takes only CLOSURE [--root ...]... \
      [--grounded|--replay-only] [-o OUT.o] [--cert FILE] [--emit-cert FILE] [--no-opt] \
      [--exe FILE [--stdin] [--embed-cert|--no-embed-cert] [--stack BYTES] [--region BYTES]] \
      [--rc auto|on] [--isa base|modern|avx512] [--dump-ir natcells]"
  if !o.natCells && o.dumps.contains "natcells" then
    throw "--dump-ir natcells applies only with --nat-cells"
  if cmd == .compile && lvl == .grounded && o.machine then
    throw s!"the grounded level (the default) refuses --machine (HOOK (b) grounding covers plain \
      and standard-input executables only); {shapeOnlyHint}"
  if o.isa == some .avx512 && o.embedCert then
    if o.natCells then
      throw "--isa avx512 cannot embed a certificate in --exe (Mode 0x03 .ix.cert supports only \
        --isa base or --isa modern); pass --no-embed-cert for an executable with no certificate \
        and no end-to-end claim"
    else
      throw "--isa avx512 cannot embed a certificate in --exe (the .ix.cert trailer records only \
        base or modern profiles); pass --no-embed-cert for an executable with no certificate and \
        no end-to-end claim"

  if o.expectTarget.isSome || o.expectEnv.isSome then
    throw "--expect-target and --expect-env apply to verify-exe"
  -- A certificate fixes the RC policy (its format), so `--rc` with one is a usage error.
  if o.cert.isSome && o.rcExplicit then throw "cannot combine --rc with --cert"
  if cmd == .checkCert && o.cert.isNone then throw "check-cert needs --cert"
  if let some why := outputClash o then throw why
  pure o

/-- Validation for `verify-exe` options. -/
def validateVerifyExeOptions (o : Options) : Except String Options := do
  if o.verifyExe.isNone then throw "no executable given"
  if o.natCells then
    if o.certLevelExplicit && o.effectiveCertLevel == .shaped then
      throw "shape-only mode refuses verify-exe --nat-cells (use --grounded or --replay-only)"
    if o.cert.isSome && o.effectiveCertLevel == .grounded then
      throw "verify-exe --nat-cells --cert verifies a replay-only executable (pass --replay-only)"
    if o.cert.isSome && o.closure.isNone then
      throw "verify-exe --nat-cells --cert requires --closure FILE"
    if o.cert.isSome && (o.expectTarget.isSome || o.expectEnv.isSome) then
      throw "--expect-target and --expect-env apply only to grounded Mode 0x03 .ix.cert \
        executables (omit --cert)"
    if o.out.isSome || o.exe.isSome || o.emitCert.isSome || o.signatures.isSome ||
        !o.dumps.isEmpty || o.rcExplicit || o.optExplicit || o.splitRecheck ||
        o.checkCt || o.experimental || o.machine || o.stdin || o.embedCert ||
        o.noEmbedCert || o.certModeExplicit then
      throw "verify-exe --nat-cells accepts only FILE [--closure FILE] \
        [--root ...]... [--cert FILE] [--stack BYTES] [--region BYTES] [--isa base|modern|avx512] \
        [--grounded|--replay-only] [--expect-target ADDR] [--expect-env ADDR] [--stats] \
        and kernel limits"
    pure o
  else
    if o.out.isSome || o.exe.isSome || o.cert.isSome || o.emitCert.isSome ||
        o.signatures.isSome || !o.dumps.isEmpty || o.rcExplicit || o.optExplicit ||
        o.splitRecheck || o.checkCt || o.experimental || o.layoutGiven ||
        o.machine || o.stdin || o.embedCert || o.certModeExplicit || !o.roots.isEmpty then
      throw "verify-exe accepts only FILE [--closure FILE] \
        [--certified|--grounded|--shape-only|--strict-shape|--uncertified|--replay-only] \
        [--expect-target ADDR] [--expect-env ADDR] [--isa base|modern|avx512] [--stats] and kernel limits"
    pure o

def parse : List String → Except String Options
  | cmd :: rest =>
    match Command.ofString? cmd with
    | some .compile => parseRest { command := cmd } rest >>= validateClosureOptions .compile
    | some .checkCert => parseRest { command := cmd } rest >>= validateClosureOptions .checkCert
    | some .verifyExe => parseRest { command := cmd } rest >>= validateVerifyExeOptions
    | none => throw s!"unknown command {cmd}"
  | [] => throw "no command"

/-! ## Reports -/

def lamNodes (P : Lam.Program) : Nat := P.globalList.foldl (fun n (_, g) => n + g.body.nodes) 0
def anfNodes (A : Anf.Program) : Nat := A.globalList.foldl (fun n (_, g) => n + g.body.nodes) 0

/-- A level as text. -/
def dump (a : Artifact) : String → String
  | "lam" => "\n".intercalate (a.lam.globalList.map fun (g, gl) =>
      s!"g{g} [{gl.key.render}] := {reprStr gl.body}")
  | "anf" => a.anf.render
  | "fir" => a.fir.render
  | "cfg" => a.cfg.render
  | "lir" => a.lowered.program.text
  | "xv" => a.xv.text
  | "xl" => a.xl.text
  | l => s!"(no level {l})"

def driverArgs (r : Root) : String :=
  match r.driverType with
  | some (t, s) => s!"--type {t} --sig '{s}'"
  | none => "(no readback type)"

/-- The roots' signatures for the driver (and the runner). -/
def signaturesJson (a : Artifact) : Lean.Json :=
  Lean.Json.mkObj [("roots", Lean.Json.arr (a.roots.toArray.map fun r =>
    Lean.Json.mkObj [("name", r.name), ("symbol", r.symbol), ("params", Lean.toJson r.params),
      ("type", match r.driverType with | some (t, _) => Lean.Json.str t | none => .null),
      ("sig", match r.driverType with | some (_, s) => Lean.Json.str s | none => .null)]))]

def statsLines (a : Artifact) (outcomes : Option (List Xv.Alloc.Outcome)) : List String :=
  let lir := a.lowered.program
  let lirBlocks := lir.funcs.foldl (fun n f => n + f.blocks.size) 0
  let alloc := match outcomes with
    | some os =>
      let scan := os.countP (· matches .scan)
      s!"allocation: linear scan accepted for {scan} of {os.length} functions, all slots for the rest"
    | none => "allocation: from the given certificate"
  let edits := a.backend.stacked.program.blocks.size
  [s!"src: {a.src.size} constants, {a.src.roots.length} roots, {a.checked.reached.length} reached",
   s!"lam: {a.lam.size} globals, {lamNodes a.lam} nodes",
   s!"anf: {a.anf.size} globals, {anfNodes a.anf} nodes",
   s!"cfg: {a.cfg.size} functions, {a.cfg.blocks} blocks, {a.cfg.instrs} instructions and terminators",
   s!"lir: {lir.funcs.size} functions, {lirBlocks} blocks, {lir.size} statements and terminators",
   alloc,
   s!"x86: {edits} blocks after stacking, text {a.backend.encoded.text.size} bytes, object {a.object.size} bytes"] ++
  a.roots.map fun r => s!"root {r.name}: {r.symbol}, parameters {r.params}, driver {driverArgs r}"

/-- What the closure is, by its identity: the envelope, the constant root and,
for a role-bound envelope, the binding hash (the role table's address) and the
table the kernel admitted. -/
def envelopeLine (inp : Recheck.Input) : String :=
  let env := inp.env
  let t := inp.kernel.acc.table
  match env.binding with
  | some b =>
    s!"environment: role-bound (0xE5), root {env.root}, role table {b.address} \
      ({t.bound.size} roles bound, specification version {t.version})"
  | none => s!"environment: unbound (0xE4), root {env.root}"

/-! ## Commands -/

def cliErr (code message : String) : Err := { stage := .cli, code, message }

def readBin (f : FilePath) : ExceptT Err IO ByteArray := do
  (IO.FS.readBinFile f).toBaseIO >>= fun
    | .ok b => pure b
    | .error e => throw (cliErr "cli.read" s!"{f}: {e}")

def readText (f : FilePath) : ExceptT Err IO String := do
  (IO.FS.readFile f).toBaseIO >>= fun
    | .ok t => pure t
    | .error e => throw (cliErr "cli.read" s!"{f}: {e}")

/-- A certified CLI certificate: zero-RC (route `plain`), plain-RC (`rc`), certified `--opt`
zero-RC (`opt`), certified `--opt` plain-RC (`rcOpt`). -/
inductive CliCert where
  | zeroRc (cert : Cert)
  | plainRc (cert : RcReplay.Cert)
  | zeroRcOpt (cert : OptReplay.OptReplayCert)
  | plainRcOpt (cert : OptReplay.RcOptReplayCert)

def CliCert.base : CliCert → Cert
  | .zeroRc c => c
  | .plainRc c => c.base
  | .zeroRcOpt c => c.base
  | .plainRcOpt c => c.rc.base

/-- The `.ix.cert` replay route recording this certificate's format. -/
def CliCert.route : CliCert → X86.Exe.Cert.Route
  | .zeroRc _ => .plain
  | .zeroRcOpt _ => .opt
  | .plainRc _ => .rc
  | .plainRcOpt _ => .rcOpt

/-- The typed replay certificate the checker consumes. -/
def CliCert.routeCert : CliCert → RouteCert
  | .zeroRc c => .plain c
  | .zeroRcOpt c => .opt c
  | .plainRc c => .rc c
  | .plainRcOpt c => .rcOpt c

def CliCert.isPlainRc : CliCert → Bool
  | .plainRc _ | .plainRcOpt _ => true
  | .zeroRc _ | .zeroRcOpt _ => false

/-- The certificate a file is, along the route its header names (`RouteCert.ofBytes`): the reader
of `check-cert` and `compile --cert`, with every decode limit. -/
def CliCert.ofBytes (certBytes : ByteArray) : Except Err CliCert := do
  match ← RouteCert.ofBytes certBytes with
  | .plain c => pure (.zeroRc c)
  | .opt c => pure (.zeroRcOpt c)
  | .rc c => pure (.plainRc c)
  | .rcOpt c => pure (.plainRcOpt c)

/-- The replay half of `checkCert`: the file read (`CliCert.ofBytes`), its
relevance annotation checked to be the annotator's (Stage A, `checkCanonicalRelevance`), the
certificate replayed (`Recheck.run`, `RcReplay.runUnified`, `OptReplay.runOpt`,
or `OptReplay.runOptRc`), and decoded Ixon v5 `Definition.asserts` enforced. -/
private def checkCertReplay (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let cc ← CliCert.ofBytes certBytes
  unless checkCanonicalRelevance cfg inp cc.base.table cc.base.relevance do
    throw { stage := .relevance, code := "relevance-canonical",
            message := "certificate relevance annotation does not match canonical annotator output" }
  match cc with
  | .zeroRc cert =>
    let a ← DefAsserts.runWithReading cfg inp.program inp.kernel.rd cert
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRc cert =>
    let rcArt ← DefAsserts.runRcWithReading cfg inp.program inp.kernel.rd cert
    let a ← rcArt.toRecheckArtifact cert
    return (cc, a)
  | .zeroRcOpt cert =>
    let optArt ← OptReplay.runOpt cfg inp.program cert
    OptReplay.checkOptWithReading inp.kernel.rd optArt cert
    let a := optArt.toRecheckArtifact
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRcOpt cert =>
    let rcOptArt ← OptReplay.runOptRc cfg inp.program cert
    OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert
    return (cc, rcOptArt.toRecheckArtifact)

/-- The replay half of `checkCertSplit`: the certified per-function
split back-half rechecker (`Recheck.Split`) with identical Stage A relevance, `DefAsserts`,
and `Compile.zeroPolicy` enforcement. -/
private def checkCertSplitReplay (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let cc ← CliCert.ofBytes certBytes
  unless checkCanonicalRelevance cfg inp cc.base.table cc.base.relevance do
    throw { stage := .relevance, code := "relevance-canonical",
            message := "certificate relevance annotation does not match canonical annotator output" }
  match cc with
  | .zeroRc cert =>
    let a ← Recheck.Split.runSplit cfg inp.program cert
    DefAsserts.checkWithReading inp.kernel.rd a cert
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRc cert =>
    let rcArt ← Recheck.Split.runRcUnifiedSplit cfg inp.program cert
    DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert
    let a ← rcArt.toRecheckArtifact cert
    return (cc, a)
  | .zeroRcOpt cert =>
    let optArt ← Recheck.Split.runOptSplit cfg inp.program cert
    OptReplay.checkOptWithReading inp.kernel.rd optArt cert
    let a := optArt.toRecheckArtifact
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRcOpt cert =>
    let rcOptArt ← Recheck.Split.runOptRcSplit cfg inp.program cert
    OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert
    return (cc, rcOptArt.toRecheckArtifact)

/-- Refuses an artifact whose program runs an instruction the required target `cfg.requireIsa`
(an explicit `--isa`) does not admit (`Xv.Select.programAllowsIsa`, recomputed from the replayed program; without a target
every program is admitted). -/
def checkIsa (cfg : Config) (a : Artifact) : Except Err Unit :=
  if Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program then pure ()
  else throw { stage := .x86, code := "x86.isa",
               message := "replayed program runs an instruction outside the --isa target" }

/-- **`check-cert`'s verifier**, on a certificate file: `checkCertReplay` (the file read, its
relevance annotation checked canonical, the certificate replayed, `Definition.asserts` enforced),
then `checkIsa`. `compile` runs it on the file it is about to write, so a successful compile is
one whose written certificate this accepts. -/
def checkCert (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let r ← checkCertReplay cfg inp certBytes
  checkIsa cfg r.2
  pure r

/-- Split back-half twin of `checkCert` (`--split-recheck`): `checkCertSplitReplay`, then
`checkIsa`. -/
def checkCertSplit (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let r ← checkCertSplitReplay cfg inp certBytes
  checkIsa cfg r.2
  pure r

/-- Default constant-time security policy for an IxCC root export of `arity` value parameters:
`rdi` (runtime context), `rsp`, and callee-saved registers are public; the `arity` SysV value
parameter registers (`rsi`, `rdx`, `rcx`, `r8`, `r9`) and writable memory default to secret;
read-only memory and the return-address slot are public/read-only. -/
def ctPolicyForRoot (arity : Nat) : X86.Ct.CtPolicy :=
  let secretRegs : List X86.GPR := [.rsi, .rdx, .rcx, .r8, .r9].take arity
  { gpr := fun r => if secretRegs.contains r then .secret else .pub
    xmm := fun _ => .pub
    flag := fun _ => .pub
    memDefault := .secret
    roMem := .pub }

/-- Verify constant-time non-interference (`X86.Ct.ctVerifyBytes`) on every root export in
artifact `a`'s encoded x86-64 machine code (`--check-ct`). -/
def checkArtifactCt (a : Artifact) : Except Err (Array String) := do
  let text := a.backend.encoded.text
  let textBase : X86.Word := 0x400000
  let mut lines : Array String := #[]
  for r in a.roots do
    let some (_, blockId) := a.backend.exports.find? (·.1 == r.symbol)
      | throw { stage := .x86, code := "x86.ct",
                message := s!"{r.symbol}: root export not found in backend exports" }
    let some entryOff := a.backend.encoded.blockOffsets[blockId.toNat]?
      | throw { stage := .x86, code := "x86.ct",
                message := s!"{r.symbol}: missing encoded offset for block {blockId}" }
    match X86.Ct.ctVerifyBytes text textBase entryOff (ctPolicyForRoot r.params) with
    | .ok cert =>
      lines := lines.push s!"ct: verified {r.symbol} ({cert.invariants.length} reachable offsets, {r.params} secret params)"
    | .error viol =>
      throw { stage := .x86, code := "x86.ct",
              message := s!"{r.symbol}: constant-time violation at offset {viol.offset} (rip {viol.rip}): {repr viol.kind}" }
  pure lines

/-- Automatic RC policy production (`--rc auto`) parameterized by whether certified LIR
optimization (`opt`) is enabled. Never falls back to immortal if written contracts or
`assert.*` constraints would be weakened. -/
private def produceAutoWith (opt : Bool) (cfg : Config) (inp : Input) :
    Except Err (ByteArray × List Xv.Alloc.Outcome × Option String × Array Src.Diag) := do
  let front ← RcReplay.produceFir cfg inp
  let finishZero : Except Err (ByteArray × List Xv.Alloc.Outcome) :=
    if opt then do
      let p ← OptReplay.finishZeroRcOptCert cfg front
      pure (p.bytes, p.alloc)
    else do
      let p ← RcReplay.finishZeroRcCert cfg front
      pure (p.bytes, p.alloc)
  match RcReplay.autoPolicy front with
  | .zeroRc =>
    let (certBytes, alloc) ← finishZero
    pure (certBytes, alloc, some "zero-rc", front.wordHints)
  | .plainRc =>
    let plainRes : Except Err (ByteArray × List Xv.Alloc.Outcome) :=
      if opt then do
        let (p, _) ← OptReplay.produceOptPlain cfg inp front
        pure (p.bytes, p.alloc)
      else do
        let (p, _) ← RcReplay.producePlain cfg inp front
        pure (p.bytes, p.alloc)
    match plainRes with
    | .ok (certBytes, alloc) => pure (certBytes, alloc, some "plain-rc", front.wordHints)
    | .error reason =>
      if !Own.Plain.writtenHonoured front.enrichedFir .leaf .leaf ||
          reason.code.startsWith "assert." then
        throw reason
      let (certBytes, alloc) ← finishZero
      pure (certBytes, alloc,
        some s!"immortal (plain RC refused: {reason.stage.name}: {reason.code}: {reason.message})",
        front.wordHints)

/-- The certificate file `compile` writes under optimization flag `opt` and `--rc` mode `rc`
(the producer's), with the
allocation outcomes, for `--rc auto` the policy compiled under, and the word hints after admission
(stage W1). -/
def produceCertWith (opt : Bool) (rc : RcMode) (cfg : Config) (inp : Input) :
    Except Err (ByteArray × List Xv.Alloc.Outcome × Option String × Array Src.Diag) :=
  match rc with
  | .auto => produceAutoWith opt cfg inp
  | .off =>
    if opt then do
      let p ← OptReplay.produceOptWith cfg inp
      pure (p.bytes, p.alloc, none, p.wordHints)
    else do
      let p ← produceWith cfg inp
      pure (p.bytes, p.alloc, none, p.wordHints)
  | .on =>
    if opt then do
      let p ← OptReplay.produceOptRcWith cfg inp
      pure (p.bytes, p.alloc, none, p.front.wordHints)
    else do
      let p ← RcReplay.produceWith cfg inp
      pure (p.bytes, p.alloc, none, p.front.wordHints)

/-- The certificate file `compile` writes without `--opt` under `--rc` mode `rc`. -/
def produceCert (rc : RcMode) (cfg : Config) (inp : Input) :
    Except Err (ByteArray × List Xv.Alloc.Outcome × Option String × Array Src.Diag) :=
  produceCertWith false rc cfg inp

/-- `checkCertReplay` for standard-input executables (`--stdin`): replays under
`Recheck.runBytes`, `RcReplay.runUnifiedBytes`, `OptReplay.runOptBytes`, or
`OptReplay.runOptRcBytes`. -/
def checkCertBytesReplay (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let cc ← CliCert.ofBytes certBytes
  unless checkCanonicalRelevance cfg inp cc.base.table cc.base.relevance do
    throw { stage := .relevance, code := "relevance-canonical",
            message := "certificate relevance annotation does not match canonical annotator output" }
  match cc with
  | .zeroRc cert =>
    let a ← DefAsserts.runBytesWithReading cfg inp.program inp.kernel.rd cert
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRc cert =>
    let rcArt ← RcReplay.runUnifiedBytes cfg inp.program cert
    DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert
    let a ← rcArt.toRecheckArtifactBytes cert
    return (cc, a)
  | .zeroRcOpt cert =>
    let optArt ← OptReplay.runOptBytes cfg inp.program cert
    OptReplay.checkOptWithReading inp.kernel.rd optArt cert
    let a := optArt.toRecheckArtifact
    let _ ← Compile.zeroPolicy a
    return (cc, a)
  | .plainRcOpt cert =>
    let rcOptArt ← OptReplay.runOptRcBytes cfg inp.program cert
    OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert
    return (cc, rcOptArt.toRecheckArtifact)

/-- `checkCert` for standard-input executables (`--stdin`): `checkCertBytesReplay`, then
`checkIsa`. -/
def checkCertBytes (cfg : Config) (inp : Input) (certBytes : ByteArray) :
    Except Err (CliCert × Artifact) := do
  let r ← checkCertBytesReplay cfg inp certBytes
  checkIsa cfg r.2
  pure r

/-- `produceCertWith` for standard-input executables (`--stdin`), supporting `--opt` and
`--rc off|on|auto`. -/
def produceCertBytes (opt : Bool) (rc : RcMode) (cfg : Config) (inp : Input) :
    Except Err (ByteArray × List Xv.Alloc.Outcome × Option String × Array Src.Diag) := do
  if opt then
    match rc with
    | .off =>
      let p ← OptReplay.produceOptWithBytes cfg inp
      pure (p.bytes, p.alloc, none, p.wordHints)
    | .on =>
      let p ← OptReplay.produceOptRcWithBytes cfg inp
      pure (p.bytes, p.alloc, none, p.front.wordHints)
    | .auto =>
      let front ← RcReplay.produceFir cfg inp
      match Own.Plain.selectRcPolicyForSrc front.src front.fir with
      | .zeroRc =>
        let p ← OptReplay.finishZeroRcOptCertBytes cfg front
        pure (p.bytes, p.alloc, some "zero-rc", front.wordHints)
      | .plainRc =>
        match OptReplay.finishPlainRcOptCertBytes cfg front >>= fun p =>
            OptReplay.runOptRcBytes cfg inp.program p.cert >>= fun _ => pure p with
        | .ok p => pure (p.bytes, p.alloc, some "plain-rc", front.wordHints)
        | .error reason =>
          if reason.code.startsWith "assert." then throw reason
          let p ← OptReplay.finishZeroRcOptCertBytes cfg front
          pure (p.bytes, p.alloc,
            some s!"immortal (plain RC refused: {reason.stage.name}: {reason.code}: {reason.message})",
            front.wordHints)
  else
    match rc with
    | .off =>
      let p ← produceWithBytes cfg inp
      pure (p.bytes, p.alloc, none, p.wordHints)
    | .on =>
      let p ← RcReplay.produceWithBytes cfg inp
      pure (p.bytes, p.alloc, none, p.front.wordHints)
    | .auto =>
      let front ← RcReplay.produceFir cfg inp
      match Own.Plain.selectRcPolicyForSrc front.src front.fir with
      | .zeroRc =>
        let p ← RcReplay.finishZeroRcCertBytes cfg front
        pure (p.bytes, p.alloc, some "zero-rc", front.wordHints)
      | .plainRc =>
        match RcReplay.finishPlainRcCertBytes cfg front >>= fun p =>
            RcReplay.runUnifiedBytes cfg inp.program p.cert >>= fun _ => pure p with
        | .ok p => pure (p.bytes, p.alloc, some "plain-rc", front.wordHints)
        | .error reason =>
          if reason.code.startsWith "assert." then throw reason
          let p ← RcReplay.finishZeroRcCertBytes cfg front
          pure (p.bytes, p.alloc,
            some s!"immortal (plain RC refused: {reason.stage.name}: {reason.code}: {reason.message})",
            front.wordHints)

/-- An attempt at a configuration with the middle end's inline-round retry and, if that fails at
any stage, again without it (each run is the proved composition at its own configuration). -/
def withRetry {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] {α : Type} (cfg : Config)
    (attempt : Config → m α) : m α :=
  if cfg.budgets.retryInline then
    tryCatch (attempt cfg) fun e => tryCatch (attempt cfg.noRetry) fun _ => throw e
  else attempt cfg

/-- What `compile` computes without a given certificate, as a pure function: the certificate file
it writes (`produceCert`) and `check-cert`'s verdict on that file (`checkCert`), with the retry. -/
def compileCert (rc : RcMode) (cfg : Config) (inp : Input) :
    Except Err (ByteArray × CliCert × Artifact) :=
  withRetry cfg fun cfg => do
    let (certBytes, _, _, _) ← produceCert rc cfg inp
    let (cc, a) ← checkCert cfg inp certBytes
    pure (certBytes, cc, a)

def timed {ε α : Type} (action : ExceptT ε IO α) : ExceptT ε IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← action
  return (r, (← IO.monoMsNow) - t0)

/-- A pure stage, evaluated when the action runs (so `timed` measures it). -/
def lift {α : Type} (x : Unit → Except Err α) : ExceptT Err IO α := ExceptT.mk (IO.lazyPure x)

/-- Auto-discovered ingress when `--equations` is omitted: decodes the envelope, resolves
`--root` specs (`NAME`, `<64-hex>`, `NAME=<64-hex>`, or default `entry`/`main`), runs the
certified kernel's acceptance and N5 mode check, discovers `.eqn`/`.word` proposals from
theorem statements alone (`Src.AutoHints.discover`), and finishes Src ingress + faithful
reading. Returns `(input, proposalCount, autoHintsMs, eqBytes)`. -/
def ingressAuto (bytes : ByteArray) (roots : List String)
    (limits : Ix.Kernel.Admission.Limits) (needEqBytes : Bool) :
    ExceptT Err IO (Input × Nat × Nat × ByteArray) := do
  let env ← lift fun _ =>
    -- `Recheck.decodeEnvAt`: the wire decoder's caps raised to explicitly raised kernel limits
    -- (e.g. >16 MiB closures) and never lowered, so lowered limits reach `KernelFront.accept`
    -- and exit with status 6 (`kernel-limit.*`).
    (Recheck.decodeEnvAt bytes limits).mapError fun m =>
      { stage := .ingress, code := "decode", message := m }
  let chosen ← lift fun _ =>
    (Src.AutoHints.resolveRoots env roots).mapError fun m =>
      { stage := .cli, code := "cli.root", message := m }
  let acc ← lift fun _ =>
    (Src.KernelFront.accept env limits).mapError fun r =>
      { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  let pins := Src.KernelFront.pinsOfTable acc.table
  let (proposals, tAutoMs) ← timed (lift fun _ => .ok (Src.AutoHints.discover env pins))
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : Src.Hints := { roots := namedRoots, proposals }
  let records ← lift fun _ =>
    (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins)).mapError fun m =>
      { stage := .ingress, code := "decode", message := m }
  lift fun _ =>
    (Src.KernelFront.defaultModeCheck { acc with eqns := modeCheckEqns hints }).mapError fun r =>
      { stage := .ingress, code := "mode-check", message := r.report }
  let p ← lift fun _ =>
    (Src.Ingress.readConsts env records (namedRoots.map (·.1))).mapError fun m =>
      { stage := .ingress, code := "ingress", message := m }
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← lift fun _ =>
    (Src.KernelFront.Reading.build acc p).mapError fun m =>
      { stage := .ingress, code := "faithful", message := m }
  let inp : Input := { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }
  let eqBytes := if needEqBytes then hints.encode else ByteArray.empty
  pure (inp, proposals.size, tAutoMs, eqBytes)

/-! ## Outcomes and exit statuses -/

/-- How a run of `ixcc` failed, as its exit status reports it (`Outcome.exitCode`; the module's
table). -/
inductive Outcome where
  /-- The program is outside what the compiler accepts (exit 1). -/
  | declined
  /-- The command line is malformed, or a file or root it names cannot be used (exit 2). -/
  | usage
  /-- A certificate or an artifact failed a check (exit 3). -/
  | rejected
  /-- The compiler failed in a way that is its own fault (exit 4). -/
  | internal
  deriving DecidableEq, Repr, Inhabited

def Outcome.exitCode : Outcome → UInt32
  | .declined => 1
  | .usage => 2
  | .rejected => 3
  | .internal => 4

/-- A failed run: its outcome and its error. -/
structure Failure where
  outcome : Outcome
  err : Err
  deriving Inhabited

/-- The outcome of `e`, raised in a step whose failures are `k`: `cli.*` codes are usage errors,
`rt.internal` the compiler's own failure and `assert.*` a declined program wherever they arise;
any other code takes the step's outcome. -/
def classify (k : Outcome) (e : Err) : Outcome :=
  if e.code.startsWith "cli." then .usage
  else if e.code == "rt.internal" then .internal
  else if e.code.startsWith "assert." then .declined
  else k

/-- A step whose failures are `k` (`classify`). -/
def phase {α : Type} (k : Outcome) (x : ExceptT Err IO α) : ExceptT Failure IO α :=
  ExceptT.adapt (fun e => { outcome := classify k e, err := e }) x

/-- A failure of outcome `k` with error `e`. -/
def failure {α : Type} (k : Outcome) (e : Err) : ExceptT Failure IO α := throw { outcome := k, err := e }

/-! ## Outputs, all or nothing -/

/-- A file a run writes, whole. -/
structure Output where
  path : FilePath
  bytes : ByteArray
  /-- Mode 0755 (an executable), else as created. -/
  executable : Bool := false

/-- Remove `f` if it is a regular file or a symbolic link (never a directory or a device);
errors are ignored. -/
def removeFileIfAny (f : FilePath) : IO Unit := do
  match ← f.symlinkMetadata.toBaseIO with
  | .ok m =>
    if m.type == .file || m.type == .symlink then
      try IO.FS.removeFile f catch _ => pure ()
  | .error _ => pure ()

/-- The outputs of `o` (`Options.outputs`) that exist, as any kind of file, before a run begins:
the ones a failure must leave alone. -/
def existingOutputs (o : Options) : IO (List FilePath) := do
  let mut found : List FilePath := []
  for f in o.outputs do
    match ← f.symlinkMetadata.toBaseIO with
    | .ok _ => found := f :: found
    | .error _ => pure ()
  return found.reverse

/-- Remove the outputs of `o` that are not in `preExisting` (`existingOutputs`, taken before the
run): a failed or interrupted run leaves no output it created, and never deletes a file that was
there before it. -/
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

/-- Write `outs` all or nothing: each to a temporary file beside it, then each renamed into
place. If a write or a rename fails (`cli.write`, a usage error), every temporary file is
removed, and so is every output already renamed into place that is not in `preExisting`; a
pre-existing file is never deleted, so one already replaced by a rename keeps this run's content. -/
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

/-- What a run writes and prints on standard output, computed before anything is written. -/
structure Plan where
  outputs : Array Output := #[]
  stdout : Array String := #[]

/-! ## Running a command -/

/-- The claim `--embed-cert` binds, as it prints it. -/
def claimLine (c : CompileClaim) : String :=
  s!"executable certificate verified: target {c.target}, policy {repr c.policy}, \
    environment root {c.env}"

/-! ## The pure-compiler path (`Compile.compile`) -/

/-- Whether a run delegates directly to `IxCC.Compile.compile` (`compile --no-opt` with no
`--equations` sidecar, no given certificate, no `--split-recheck`, and no `--check-ct`). -/
def Options.defaultPath (o : Options) : Bool :=
  o.command == "compile" && o.cert.isNone && !o.opt &&
    !o.splitRecheck && !o.checkCt && !o.stdin && !o.natCells && o.isa.isNone

/-- The pure compiler's policy request for `--rc`. -/
def RcMode.toCompile : RcMode → Compile.Rc
  | .off => .off
  | .on => .on
  | .auto => .auto

/-- The outcome of a refusal of `Compile.check` or `Compile.build`: the policy recheck
(`exe.cert.policy`), the seed-closure check (`kf4`) and the certificate checker's Stage A
(`relevance-canonical`) are rejections (an artifact failed a check); anything else is a
decline (`classify`: `cli.*` usage, `rt.internal` internal, `assert.*` declined; a kernel
limit exits 6, `main`). -/
def compileOutcome (e : Err) : Outcome :=
  if e.code == "exe.cert.policy" || e.code == "kf4" || e.code == "relevance-canonical" then .rejected
  else classify .declined e

/-- How a refusal names source constant `c` of `inp`: `Name (#address)` when the closure's name
table names its record, else `#address`; `none` when `c` has no input record. -/
def originLabel (inp : Input) (names : Std.HashMap _root_.Address String) (c : Nat) :
    Option String :=
  match inp.kernel.rd.key? c with
  | some (.id a) =>
    match names[a]? with
    | some n => some s!"{n} (#{a})"
    | none => some s!"#{a}"
  | _ => none

/-- The closure's name table keyed by record address (empty when the closure has none). -/
def originNames (inp : Input) : Std.HashMap _root_.Address String :=
  match Src.AutoHints.extractNamedMap inp.env with
  | .ok m => m.fold (fun acc n a => acc.insert (Src.KernelFront.kaddr a) n) {}
  | .error _ => {}

/-- The assertion line of a compile, `none` when no constant of the closure carries a
non-default `Definition.asserts`. A constant counts as checked when some function of the
replayed program originates from it: the assertion checkers run over every such function. The
others have no compiled function in the target's reach (never reached, or inlined into a caller,
which `checkMidNoUnsafeInline` gates); their assertions are not part of the claim, and the line
names them. -/
def assertsLine (inp : Input) (a : Artifact) : Option String :=
  let written := (inp.kernel.rd.assertsMap inp.program).toList.map (·.1)
  if written.isEmpty then none else
  let reached := a.cfg.funList.filterMap fun (_, fd) => DefAsserts.gkeyOrigin? fd.key
  let (checked, unreached) := written.partition reached.contains
  let base := s!"assertions: {checked.length} checked on constants the target reaches"
  if unreached.isEmpty then some base else
  let names := originNames inp
  let labels := unreached.map fun c => (originLabel inp names c).getD s!"constant {c}"
  some s!"{base}; {unreached.length} not claimed, no compiled function in the target's reach: \
    {", ".intercalate labels}"

/-- Name the source constants an `assert.*` refusal mentions: the checkers write a source
constant as `constant <c>` (its ingress index), which only the CLI, holding the closure's
reading and name table, can turn into `originLabel`. Other errors are unchanged. -/
def nameOrigins (inp : Input) (e : Err) : Err :=
  if !e.code.startsWith "assert." then e else
  let names := originNames inp
  let parts := e.message.splitOn "constant "
  let rest := parts.tail.map fun p =>
    let digits := (p.takeWhile Char.isDigit).toString
    match digits.toNat?.bind (originLabel inp names) with
    | some l => l ++ (p.drop digits.length).toString
    | none => "constant " ++ p
  { e with message := String.join (parts.headD "" :: rest) }

/-- A pure step of the compiler, its refusal classified by `compileOutcome`. -/
def compileStep {α : Type} (x : Unit → Except Err α) : ExceptT Failure IO α :=
  ExceptT.adapt (fun e => { outcome := compileOutcome e, err := e }) (lift x)

/-- The policy line `--rc auto` prints: the reason plain RC was refused (`Checked.note`), or the
policy compiled under. -/
def policyLine (c : Compile.Checked) : String :=
  match c.note with
  | some n => n
  | none =>
    match c.policy with
    | .zeroRc => "zero-rc"
    | .plainRc => "plain-rc"
    | .immortal => "immortal"

/-- The certificate `check` accepted, in the zero-RC format's shape (its base). -/
def checkedCert (c : Compile.Checked) : Cert :=
  match c.replay with
  | .zero cert _ => cert
  | .plain cert _ _ => cert.base

/-- **`--embed-cert` on the default path**: the returned executable with the `.ix.cert` v1
trailer made from what `compile` returned (the claim's six-field projection
`Compile.Claim.legacy`, the certificate file, the environment's bytes, the derived hints as a
sidecar, the root's name), once the executable verifier (`Exe.Cert.verifyExeBytes`, what
`verify-exe` runs, under the run's kernel limits) has accepted these very bytes and returned
that claim (else rejected, and nothing is written). The core under the trailer is the returned
executable, byte for byte. -/
def embedOutput (envBytes : ByteArray) (opts : Compile.Options) (c : Compile.Checked)
    (out : Compile.Output) (limits : Ix.Kernel.Admission.Limits)
    (verify : ByteArray → Except Err Exe.Cert.VerifiedExe :=
      fun b => Exe.Cert.verifyExeBytes b none none limits)
    (certMode : UInt8 := X86.Exe.Cert.modeRecheck)
    (certLevel : X86.Exe.Cert.CertLevel := .replayOnly) (trapAllowed : Bool := false)
    (shapeBytes : ByteArray := ByteArray.empty) :
    ExceptT Failure IO (ByteArray × Nat × CompileClaim) := do
  let payload : X86.Exe.Cert.Payload := {
    exeKind := opts.kind
    stack := opts.layout.stack
    region := opts.layout.region
    rootNames := c.inp.names
    claimBytes := out.claim.legacy.toClaimBytes
    certBytes := out.cert
    envBytes
    eqBytes := c.inp.hints.encode
    certLevel
    trapAllowed
    shapeBytes
    route := match c.replay with
      | .zero .. => .plain
      | .plain .. => .rc }
  let (file, paySz) ←
    if certMode == X86.Exe.Cert.modeSuccinct then do
      let (file, paySz, _, _) ← phase .declined (lift fun _ =>
        Exe.Cert.buildMode02FromCore out.exe out.claim.legacy c.replay.artifact opts.layout payload)
      pure (file, paySz)
    else do
      let encoded := payload.encode
      let file ← phase .declined (lift fun _ => (X86.Exe.Cert.attachTrailer out.exe encoded).mapError fun e =>
        Exe.err "exe.cert.attach" e.render)
      pure (file, encoded.size)
  let v ← phase .rejected (lift fun _ => verify file)
  unless v.claim == out.claim.legacy && v.certMode == certMode && v.certLevel == certLevel do
    failure .rejected (Exe.err "exe.cert.claim"
      "the executable verifier returned another claim, cert mode, or cert level than the one compiled")
  pure (file, paySz, out.claim.legacy)

/-- HOOK (a) on what `Compile.check` accepted: the scalar discipline (`Compile.checkShape`), else,
for a plain executable refused on its shape, the trap-allowing one (`Compile.checkShapeT`).
Returns whether the trap-allowing check is the one that accepted, and the certificate it accepted. -/
def checkShapeOrT (rep : Compile.Replay) (n : Nat) (kind : X86.Exe.Cert.ExeKind) :
    Except Err (Bool × SrcShape.Cert) :=
  match Compile.checkShape rep n with
  | .ok sc => .ok (false, sc)
  | .error e =>
    if kind == .plain && e.code.startsWith "shape." then
      match Compile.checkShapeT rep n with
      | .ok sc => .ok (true, sc)
      | .error eT => .error { e with message := s!"{e.message}; trap-allowing shape check: {eT.message}" }
    else .error e

/-- HOOK (a) on a replayed artifact: `Exe.Cert.checkArtifactShape`, else, for a plain executable
refused on its shape, `Exe.Cert.checkArtifactShapeT`. Returns whether the trap-allowing check is
the one that accepted, and the certificate it accepted, each proposed by the untrusted producer
(`Exe.Cert.produceShape`, `Exe.Cert.produceShapeT`). -/
def checkArtifactShapeOrT (policy : CompilePolicy) (kind : X86.Exe.Cert.ExeKind) (arity : Nat)
    (a : Artifact) : Except Err (Bool × SrcShape.Cert) :=
  let sc := Exe.Cert.produceShape a
  match Exe.Cert.checkArtifactShape policy kind arity (Shape.Codec.encode sc) a with
  | .ok _ => .ok (false, sc)
  | .error e =>
    if kind == .plain && e.code.startsWith "shape." then
      let scT := Exe.Cert.produceShapeT a
      match Exe.Cert.checkArtifactShapeT policy kind arity (Shape.Codec.encode scT) a with
      | .ok _ => .ok (true, scT)
      | .error eT => .error { e with message := s!"{e.message}; trap-allowing shape check: {eT.message}" }
    else .error e

/-- The refusal of a `String` result the `String`-result gate accepts and whose shape
certificate `strResShapeB` does not read through its byte field. -/
def strResShapeRefusal : String :=
  "strResShape: the shape certificate does not type root 0's result as String.ofByteArray with \
    a field 0 read at ByteArray (strResShapeB)"

/-- HOOK (a) + HOOK (b) on what `Compile.check` accepted: the scalar shape discipline and its
grounding (`Compile.checkShape`, `Compile.checkGroundReplay`), else, for a plain executable refused
on its shape, the trap-allowing shape discipline and the array grounding (`Compile.checkShapeT`,
`Compile.checkGroundReplayT`). A program the scalar shape check accepts and its grounding refuses
stays refused, except, when `dataResults` is set (object output; the executable route has no
data-result reader), a plain build whose result type grounding refuses (`groundResultTypeRefusal`):
that one is grounded by the data-result gate `Compile.checkGroundReplayExt` when it accepts.
Likewise on the trap-allowing route: a result type the array grounding refuses
(`groundArrayResultRefusal`) is grounded by `Compile.checkGroundReplayAExt` when it accepts.
Returns whether the trap-allowing route is the one that accepted, whether the data-result gate
is, whether `Compile.dataResShapeOk` holds of the result it grounded, and the shape certificate
it accepted. A grounding refusal of a root with a `String` parameter or result is
named for it (`Compile.strGroundErr`). On the trap-allowing route, a root whose result is a
`String` (`Compile.root0StrResult`) is grounded by the `String`-result gate
`Compile.checkGroundReplayAStr` instead of the array data-result gate, and accepted only where
`strResShapeB` also holds of the shape certificate (`strResShapeRefusal` otherwise). -/
def checkShapeGroundOrT (inp : Recheck.Input) (rep : Compile.Replay) (n : Nat)
    (kind : X86.Exe.Cert.ExeKind) (target : Ixon.Address) (dataResults : Bool) :
    Except Err (Bool × Bool × Bool × SrcShape.Cert) :=
  Except.mapError (Compile.strGroundErr rep.artifact.src) <|
  match Compile.checkShape rep n with
  | .ok sc =>
    match Compile.checkGroundReplay inp rep kind target sc with
    | .ok _ => .ok (false, false, false, sc)
    | .error e =>
      if dataResults && kind == .plain && groundResultTypeRefusal e then
        match Compile.checkGroundReplayExt inp rep n target with
        | .ok sig => .ok (false, true, Compile.dataResShapeOk rep sc sig.2 n, sc)
        | .error eX => .error { e with message := s!"{e.message}; data-result grounding: {eX.message}" }
      else .error e
  | .error e =>
    if kind == .plain && e.code.startsWith "shape." then
      match Compile.checkShapeT rep n with
      | .ok sc =>
        match Compile.checkGroundReplayT inp rep kind target sc with
        | .ok _ => .ok (true, false, false, sc)
        | .error eA =>
          if dataResults && kind == .plain && groundArrayResultRefusal eA then
            if Compile.root0StrResult rep.artifact.src then
              match Compile.checkGroundReplayAStr inp rep n target with
              | .ok () =>
                if Compile.strResShapeOk rep sc n then .ok (true, true, true, sc)
                else .error { eA with code := "ground.strResult", message := s!"{eA.message}; \
                  String-result grounding: {strResShapeRefusal}" }
              | .error eX =>
                .error { eX with
                  message := s!"{eA.message}; String-result grounding: {eX.message}" }
            else
              match Compile.checkGroundReplayAExt inp rep n target with
              | .ok res => .ok (true, true, Compile.dataResShapeOk rep sc res n, sc)
              | .error eX =>
                .error { eA with
                  message := s!"{eA.message}; array data-result grounding: {eX.message}" }
          else .error eA
      | .error eT => .error { e with message := s!"{e.message}; trap-allowing shape check: {eT.message}" }
    else .error e

/-- HOOK (a) + HOOK (b) on a replayed artifact: `Exe.Cert.checkArtifactShape` and
`Check.groundedFor false`, else, for a plain executable refused on its shape,
`Exe.Cert.checkArtifactShapeT` and `Check.groundedFor true`, all on the typed certificate `rc`.
When `dataResults` is set (object output only), a plain-RC root whose result type grounding
refuses is grounded by `Exe.Cert.checkArtifactGroundedExt` when it accepts, and on the
trap-allowing route one whose result type the array grounding refuses
(`groundArrayResultRefusal`) by `Exe.Cert.checkArtifactGroundedAExt`. Returns whether the
trap-allowing route is the one that accepted, whether the data-result gate is, whether
`dataResShapeB` holds of the result it grounded, and the shape certificate it accepted, proposed
by the untrusted producer. A grounding refusal of a root with a `String` parameter or result is
named for it (`Compile.strGroundErr`). On the trap-allowing route, a root whose result is a
`String` (`Compile.root0StrResult`) is grounded by the `String`-result gate
`Exe.Cert.checkArtifactGroundedAStr` instead of the array data-result gate, and accepted only
where `strResShapeB` also holds of the shape certificate (`strResShapeRefusal` otherwise). -/
def checkArtifactShapeGroundOrT (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : X86.Exe.Cert.ExeKind) (arity : Nat)
    (rc : RouteCert) (a : Artifact) (dataResults : Bool) :
    Except Err (Bool × Bool × Bool × SrcShape.Cert) :=
  Except.mapError (Compile.strGroundErr a.src) <|
  let sc0 := Exe.Cert.produceShape a
  match Exe.Cert.checkArtifactShape policy kind arity (Shape.Codec.encode sc0) a with
  | .ok sc =>
    match Check.groundedFor false cfg inp policy target kind rc a sc with
    | .ok _ => .ok (false, false, false, sc)
    | .error e =>
      if dataResults && kind == .plain && policy == .plainRc && groundResultTypeRefusal e then
        match Exe.Cert.checkArtifactGroundedExt inp policy target kind arity rc a with
        | .ok sig => .ok (false, true, IxCC.Correct.dataResShapeB a.src sc sig.2 arity, sc)
        | .error eX => .error { e with message := s!"{e.message}; data-result grounding: {eX.message}" }
      else .error e
  | .error e =>
    if kind == .plain && e.code.startsWith "shape." then
      let scT0 := Exe.Cert.produceShapeT a
      match Exe.Cert.checkArtifactShapeT policy kind arity (Shape.Codec.encode scT0) a with
      | .ok sc =>
        match Check.groundedFor true cfg inp policy target kind rc a sc with
        | .ok _ => .ok (true, false, false, sc)
        | .error eA =>
          if dataResults && kind == .plain && policy == .plainRc && groundArrayResultRefusal eA then
            if Compile.root0StrResult a.src then
              match Exe.Cert.checkArtifactGroundedAStr inp policy target kind arity rc a with
              | .ok () =>
                if IxCC.Correct.strResShapeB a.src sc arity then .ok (true, true, true, sc)
                else .error { eA with code := "ground.strResult", message := s!"{eA.message}; \
                  String-result grounding: {strResShapeRefusal}" }
              | .error eX =>
                .error { eX with
                  message := s!"{eA.message}; String-result grounding: {eX.message}" }
            else
              match Exe.Cert.checkArtifactGroundedAExt inp policy target kind arity rc a with
              | .ok res => .ok (true, true, IxCC.Correct.dataResShapeB a.src sc res arity, sc)
              | .error eX =>
                .error { eA with
                  message := s!"{eA.message}; array data-result grounding: {eX.message}" }
          else .error eA
      | .error eT => .error { e with message := s!"{e.message}; trap-allowing shape check: {eT.message}" }
    else .error e

/-- The check of the level `lvl` enforces, run on root 0: `grounded` (HOOK (a) + HOOK (b)) at
`.grounded`, `shaped` (HOOK (a)) at `.shaped`, nothing at `.replayOnly`. Returns whether the
trap-allowing route accepted, whether the data-result gate did, whether the data result's reading
was decided (`dataResShapeB`), and the shape certificate the check accepted (none at
`.replayOnly`). A refusal is the check's own,
with the flag of the weaker level that would accept it named (`withLevelHint`); no other level's
check is run in its place. -/
def checkAtLevel (lvl : X86.Exe.Cert.CertLevel)
    (grounded : Unit → Except Err (Bool × Bool × Bool × SrcShape.Cert))
    (shaped : Unit → Except Err (Bool × SrcShape.Cert)) :
    Except Err (Bool × Bool × Bool × Option SrcShape.Cert) :=
  (match lvl with
    | .grounded => (grounded ()).map fun (r : Bool × Bool × Bool × SrcShape.Cert) =>
        (r.1, r.2.1, r.2.2.1, some r.2.2.2)
    | .shaped => (shaped ()).map fun (r : Bool × SrcShape.Cert) => (r.1, false, false, some r.2)
    | .replayOnly => .ok (false, false, false, none)).mapError (withLevelHint lvl)

/-- Root 0's declared parameter kinds (`IxCC.Correct.paramKindsOf?`): `none` when every
parameter is `Nat` or one is neither `Nat` nor a word (the `Nat` routes decide the root, and
refuse it in the second case), and the kinds when every parameter is one and one is a word. -/
def wordKindsOf (src : Src.Program) : Option (Except Err (List (Option Src.Width))) :=
  match src.roots.head? with
  | some (_, root) =>
    match IxCC.Correct.paramKindsOf? src root with
    | .ok ts => if ts.any Option.isSome then some (.ok ts) else none
    | .error _ => none
  | none => none

/-- Whether an extended first-order type has a 64-bit word anywhere in it. -/
def extHasW64 : IxCC.Correct.FoTyExtP → Bool
  | .word w => decide (w = .w64)
  | .option t | .list t | .array t => extHasW64 t
  | .pair a b => extHasW64 a || extHasW64 b
  | .nat | .enum _ | .byteArray => false

/-- The code of `wordW64Refusal`. -/
def wordW64Code : String := "word.w64-root"

/-- The refusal of a root with word parameters (kinds `ts`) that has a 64-bit word among its
parameters or in its declared result. A word crosses the root boundary as a tagged immediate,
which holds only numbers below `2^63`, so such a root would answer only part of its domain. -/
def wordW64Refusal (src : Src.Program) (ts : List (Option Src.Width)) : Except Err Unit := do
  let resW64 := match src.roots.head? with
    | some (_, root) => (IxCC.Correct.extResOf? src root).any extHasW64
    | none => false
  if ts.any (· == some .w64) || resW64 then
    throw { stage := .cert, code := wordW64Code,
            message := s!"{wordW64Code}: root 0 has a 64-bit word parameter or result, and the \
              root boundary passes words as tagged immediates below 2^63" }

/-- The word-parameter route on a replay (`--no-opt`): `none` when root 0's parameters are all
`Nat`; otherwise `.ok ()` when `Compile.checkShapeRcW`, `Compile.checkGroundReplayExtW` and
`dataResShapeBW` accepted it (the hypotheses of `IxCC.Correct.checkGroundReplayExtW_direct`),
or the refusal (`wordW64Refusal` first). -/
def checkWordRoute (inp : Recheck.Input) (rep : Compile.Replay) (target : Ixon.Address) :
    Option (Except Err Unit) :=
  match rep with
  | .plain _ rc _ =>
    (wordKindsOf rc.front.src).map fun kinds => do
      let ts ← kinds
      wordW64Refusal rc.front.src ts
      let sc ← Compile.checkShapeRcW rc ts
      let sig ← Compile.checkGroundReplayExtW inp rep ts target
      unless IxCC.Correct.dataResShapeBW rc.front.src sc sig.2 ts do
        throw { stage := .cert, code := "ground.ext",
                message := "word parameters: the shape certificate does not read the result at \
                  the grounded result type" }
  | .zero _ a =>
    (wordKindsOf a.src).map fun kinds => do
      let ts ← kinds
      wordW64Refusal a.src ts
      throw { stage := .cert, code := "ground.args",
              message := "word parameters are grounded on the plain-RC route only" }

/-- The word-parameter route on a replayed plain-RC artifact (`--opt`, `--equations`): `none`
when root 0's parameters are all `Nat`; otherwise `.ok ()` when `Exe.Cert.checkArtifactShapeW`,
`Exe.Cert.checkArtifactGroundedExtW` and `dataResShapeBW` accepted it (the hypotheses of
`IxCC.Correct.checkArtifactGroundedExtW_rc_direct` and
`IxCC.Correct.checkArtifactGroundedExtW_rcOpt_direct`), or the refusal (`wordW64Refusal`
first). -/
def checkArtifactWordRoute (inp : Recheck.Input) (policy : CompilePolicy) (target : Ixon.Address)
    (kind : X86.Exe.Cert.ExeKind) (rc : Recheck.RouteCert) (a : Artifact) :
    Option (Except Err Unit) :=
  (wordKindsOf a.src).map fun kinds => do
    let ts ← kinds
    wordW64Refusal a.src ts
    unless policy == .plainRc && kind == .plain do
      throw { stage := .cert, code := "ground.args",
              message := "word parameters are grounded on plain-RC objects only" }
    let sc ← Exe.Cert.checkArtifactShapeW ts a
    let sig ← Exe.Cert.checkArtifactGroundedExtW inp target ts rc a
    unless IxCC.Correct.dataResShapeBW a.src sc sig.2 ts do
      throw { stage := .cert, code := "ground.ext",
              message := "word parameters: the shape certificate does not read the result at \
                the grounded result type" }

/-- The result `d` of `checkAtLevel lvl`, combined with the word route's result `word` at a root
with word parameters. A `wordW64Refusal` of the word route is the verdict whatever `d` and `lvl`
are, so such a root is refused by name at every level and never built. Otherwise an accepted
result stands (`.ok (false, d)`); at `.grounded`, a word route that grounded root 0 replaces a
refusal of the `Nat` routes by a grounded data result that reads (`.ok (true, …)`); otherwise
the refusal stands, the word route's refusal appended to its reason at `.grounded`. Apart from
the named refusal the word route only upgrades: no refusal becomes an exit below the level asked
for. -/
def wordRouteDecision (lvl : X86.Exe.Cert.CertLevel) (word : Option (Except Err Unit))
    (d : Except Err (Bool × Bool × Bool × Option SrcShape.Cert)) :
    Except Err (Bool × Bool × Bool × Bool × Option SrcShape.Cert) :=
  match word, d, lvl with
  | some (.error e), d, lvl =>
    if e.code == wordW64Code then .error e
    else match d, lvl with
      | .ok r, _ => .ok (false, r)
      | .error e0, .grounded =>
        .error { e0 with message := s!"{e0.message}; word parameters: {e.message}" }
      | .error e0, _ => .error e0
  | _, .ok r, _ => .ok (false, r)
  | some (.ok ()), .error _, .grounded => .ok (true, false, true, true, none)
  | _, .error e0, _ => .error e0

/-- The status line of a root grounded by the word-parameter route. -/
def wordArgsStatusLine : String :=
  "certification: grounded, data result, word arguments zero-extended to 64 bits (HOOK (a) shape \
    + HOOK (b) data-result grounding at word parameters verified; object-level: on arguments each \
    below 2^w as a full 64-bit value, every value the object returns reads back as a kernel term \
    that denotes the kernel's meaning of the call, and the object goes wrong at no clock; not \
    Tier1/Tier2; IxCC.Correct.checkGroundReplayExtW_direct)"

/-- The status line of a root grounded by the word-parameter route on a replayed artifact
(`--opt`, `--equations`). -/
def wordArgsArtStatusLine : String :=
  "certification: grounded, data result, word arguments zero-extended to 64 bits (HOOK (a) shape \
    + HOOK (b) data-result grounding at word parameters verified; object-level: on arguments each \
    below 2^w as a full 64-bit value, every value the object returns reads back as a kernel term \
    that denotes the kernel's meaning of the call, and the object goes wrong at no clock; not \
    Tier1/Tier2; IxCC.Correct.checkArtifactGroundedExtW_rc_direct, \
    checkArtifactGroundedExtW_rcOpt_direct)"

/-- Short CLI flag name for each published x86-64 profile. -/
def isaName : Xv.Select.IsaTarget → String
  | .base => "base"
  | .modern => "modern"
  | .avx512 => "avx512"

/-- The tier the replayed program needs (`Exe.Cert.requiredIsaOf`), as `verify-exe`,
`check-cert` and `compile` report it. -/
def requiresLine (p : X86.Program) : String :=
  s!"requires: {(Exe.Cert.requiredIsaOf p).render}"

/-- A pure step whose failures are `k` (`classify`): `phase` without the IO. -/
def stepE {α : Type} (k : Outcome) (x : Except Err α) : Except Failure α :=
  x.mapError fun e => { outcome := classify k e, err := e }

/-- A failure of outcome `k` with error `e`, in the pure compiler. -/
def failE {α : Type} (k : Outcome) (e : Err) : Except Failure α := .error { outcome := k, err := e }

/-- A check of the level `lvl` in the pure compiler: its refusal declines the build, with the
flag of the weaker level that would accept it named (`withLevelHint`). -/
def stepLevel {α : Type} (lvl : X86.Exe.Cert.CertLevel) (x : Except Err α) : Except Failure α :=
  stepE .declined (x.mapError (withLevelHint lvl))

/-- `compile`'s check of a build against its profile (`--isa`, base by default). The routes that
select for a profile meet it by construction; the others (plain RC without `--opt`, standard
input) select with BMI2 `mulx`. An explicit `--isa` the build exceeds is refused; a
default build that needs `x86_64-modern` is kept, with the note returned for standard error. -/
def tierCheck (o : Options) (p : X86.Program) : Except Failure (Option String) := do
  let req := Exe.Cert.requiredIsaOf p
  let tier := o.isa.getD .base
  if req.within tier then pure none
  else if o.isa.isSome then
    failE .declined (cliErr "x86.isa"
      s!"the build requires {req.render}, beyond --isa {isaName tier} (this route does not \
        select for the target)")
  else
    pure (some s!"ixcc: note: this build requires {req.render}; its route does not select for \
      the default x86_64-base profile (pass --isa modern to accept this explicitly)")

/-- A certification line as printed for an `--exe` build: under `--no-embed-cert` the
executable carries no certificate, so the line leads with that fact and states the level's
checks only as what ran on the compiled artifact at compile time; it never begins with a level. -/
def qualifyNoEmbed (noEmbedCert : Bool) (line : String) : String :=
  if noEmbedCert then
    let lead := "certification: "
    let checked := if line.startsWith lead then String.ofList (line.toList.drop lead.length) else line
    s!"certification: none carried (--no-embed-cert): the executable carries no certificate and \
      no end-to-end claim; checked at compile time on the compiled artifact only: {checked}"
  else line

/-- The refusal, at the grounded level, of a run whose checks accepted without a proved grounded
output: a data result the data-result gate grounded on the source while leaving undecided whether
the returned value reads back as a kernel term (`level.data-unread`). The weaker levels never set
`dataResult`, so an explicit `--shape-only` or `--replay-only` run is unaffected. -/
def groundedOutputRefusal (lvl : X86.Exe.Cert.CertLevel) (dataResult dataReads : Bool) :
    Option Err :=
  if lvl == .grounded && dataResult && !dataReads then
    some (Exe.err "level.data-unread" s!"the grounded level (the default) needs a proved reading \
      of the data result, and the data-result gate did not decide that the returned value reads \
      back as a kernel term; {shapeOnlyHint}, or pass --replay-only")
  else none

/-- The certification line of `check-cert`: it re-ran the replay only. -/
def checkCertStatusLine : String :=
  "certification: replay-only (check-cert re-ran the replay; shape and grounding were not \
    re-checked)"

/-- The status line of a level on a route where a proved theorem about the emitted object or
executable backs it (`certStatusLine`). -/
def certStatusLineBacked (lvl : X86.Exe.Cert.CertLevel) (viaDefaultExe : Bool := false)
    (trapAllowed : Bool := false) (dataResult : Bool := false) (dataReads : Bool := false) :
    String :=
  match lvl with
  | .shaped =>
    if trapAllowed then
      "certification: shaped, trap-allowing (HOOK (a) array shape verified, no stuck-source escape; \
        the source may trap and the executable reports it; grounding not run — kernel meaning not \
        established)"
    else
      "certification: shaped (HOOK (a) shape verified, no stuck-source escape; \
        grounding not run — kernel meaning not established)"
  | .grounded =>
    if dataResult && dataReads && trapAllowed then
      "certification: grounded, data result (HOOK (a) array shape + HOOK (b) array data-result \
        grounding with the trap-free decisions verified; object-level: every value the object \
        returns reads back as a kernel term that denotes the kernel's meaning of the call; the \
        object is stuck at no clock, and the source never traps (IxCC.Correct.trapFreeAExt_noTrap); \
        IxCC.Correct.checkGroundReplayAExt_direct, checkArtifactGroundedAExt_rc_direct, \
        checkArtifactGroundedAExt_rcOpt_direct)"
    else if dataResult && dataReads then
      "certification: grounded, data result (HOOK (a) shape + HOOK (b) data-result grounding \
        verified; object-level: every value the object returns reads back as a kernel term that \
        denotes the kernel's meaning of the call, and the object goes wrong at no clock; not \
        Tier1/Tier2; IxCC.Correct.checkGroundReplayExt_direct, checkArtifactGroundedExt_rc_direct, \
        checkArtifactGroundedExt_rcOpt_direct)"
    else if dataResult && trapAllowed then
      "certification: kernel-checked source, output conditional, data result (HOOK (a) array \
        shape + HOOK (b) array data-result grounding with the trap-free decisions verified; \
        object-level, conditional: a returned value is the view of SrcEval's value, and that \
        value's kernel reading, whenever one exists, denotes the kernel's meaning of the call; \
        that a reading exists is not proved; the source never traps \
        (IxCC.Correct.trapFreeAExt_noTrap); IxCC.Correct.checkGroundReplayAExt_object_sound, \
        checkArtifactGroundedAExt_rc_object_sound, checkArtifactGroundedAExt_rcOpt_object_sound)"
    else if dataResult then
      "certification: kernel-checked source, output conditional, data result (HOOK (a) shape + \
        HOOK (b) data-result grounding verified; object-level, conditional: a returned value is \
        the view of SrcEval's value, and that value's kernel reading, whenever one exists, \
        denotes the kernel's meaning of the call; that a reading exists is not proved; not \
        Tier1/Tier2; IxCC.Correct.checkGroundReplayExt_object_sound, \
        checkArtifactGroundedExt_rc_object_sound, checkArtifactGroundedExt_rcOpt_object_sound)"
    else if trapAllowed then
      "certification: grounded (HOOK (a) array shape + HOOK (b) kernel-meaning Tier1/Tier2 \
        grounding with the trap-free decisions verified; the source never traps: \
        IxCC.Correct.neverTraps_of_verifyExeBytesGroundedAT, \
        neverTraps_of_verifyExeBytesGroundedBytes)"
    else if viaDefaultExe then
      "certification: grounded (HOOK (a) shape + HOOK (b) kernel-meaning Tier1/Tier2 grounding \
        verified; Compile.compileCertifiedGrounded)"
    else
      "certification: grounded (HOOK (a) shape + HOOK (b) kernel-meaning Tier1/Tier2 grounding verified)"
  | .replayOnly =>
    "certification: replay-only (shape and grounding NOT enforced; stuck-source escape present)"

/-- The status line of a `String` result grounded on the array route with the trap-free
decisions, read through its byte field (`IxCCCorrect.GroundStrRes`). -/
def strResultStatusLine : String :=
  "certification: grounded, data result: String result, read through its byte field (HOOK (a) \
    array shape + HOOK (b) String-result grounding with the trap-free decisions + strResShapeB \
    verified; object-level: every value the object returns is an observation read back at \
    ByteArray as a kernel term eBA, field 0 of the kernel's meaning of the call denotes what eBA \
    denotes, and the call denotes String.ofByteArray of eBA's bytes; the object is stuck at no \
    clock, and the source never traps (IxCC.Correct.trapFreeAStr_noTrap); \
    IxCC.Correct.checkGroundReplayAStr_direct, checkArtifactGroundedAStr_rc_direct, \
    checkArtifactGroundedAStr_rcOpt_direct)"

/-- The status line of a certification level. `objectTheorem` says whether a proved theorem
about the emitted object or executable backs the grounded level on the route that ran; without
one, the line names what was checked (the source against the kernel) and does not claim the
grounded level for the output. `scalarObject` marks an object (no executable) whose root returns
a `Nat` or an enumeration, on the scalar or the trap-allowing shape route, whose theorems are
the object ones (`IxCCCorrect.GroundObject`, `IxCCCorrect.GroundObjectT`). `dataReads` marks a
data result whose reading back as a kernel term `dataResShapeB` decided
(`IxCCCorrect.GroundExtDirect`). `strResult` marks a `String` result the `String`-result gate
grounded on the array route; with `dataReads` (`strResShapeB`) its line is
`strResultStatusLine`. -/
def certStatusLine (lvl : X86.Exe.Cert.CertLevel) (viaDefaultExe : Bool := false)
    (trapAllowed : Bool := false) (dataResult : Bool := false) (objectTheorem : Bool := true)
    (scalarObject : Bool := false) (dataReads : Bool := false) (strResult : Bool := false) :
    String :=
  if strResult && dataResult && dataReads && trapAllowed && objectTheorem &&
      (match lvl with | .grounded => true | _ => false) then strResultStatusLine else
  match lvl, objectTheorem with
  | .grounded, false =>
    let trapNote := if trapAllowed then "; the trap-free decisions verified, the source never \
      traps: IxCC.Correct.trapFreeZ_noTrap, trapFreeRcF_noTrap, trapFreeStdin_noTrap" else ""
    s!"certification: kernel-checked source, output unproved (HOOK (a) shape + HOOK (b) \
      source-against-kernel check verified; no proved theorem on this route relates the emitted \
      output to the kernel's meaning of the call{trapNote})"
  | .grounded, true =>
    if scalarObject && !trapAllowed && !dataResult then
      "certification: grounded (HOOK (a) shape + HOOK (b) kernel-meaning grounding verified; \
        object-level: a returned value is an answer that agrees with the kernel's meaning of the \
        call, and the object goes wrong at no clock; IxCC.Correct.checkGroundReplay_zero_object_sound, \
        checkGroundReplay_rc_object_sound, checkArtifactGrounded_{zero,opt,rc,rcOpt}_object_sound)"
    else if scalarObject && trapAllowed && !dataResult then
      "certification: grounded (HOOK (a) array shape + HOOK (b) kernel-meaning grounding with the \
        trap-free decisions verified; object-level: a returned value is an answer that agrees with \
        the kernel's meaning of the call, and the object is stuck at no clock; the source never \
        traps: IxCC.Correct.trapFreeZ_noTrap, trapFreeRcF_noTrap; \
        checkGroundReplayT_zero_object_sound, \
        checkGroundReplayT_rc_object_sound, checkArtifactGroundedT_{zero,opt,rc,rcOpt}_object_sound)"
    else certStatusLineBacked lvl viaDefaultExe trapAllowed dataResult dataReads
  | _, _ => certStatusLineBacked lvl viaDefaultExe trapAllowed dataResult dataReads
/-- The kernel uses addresses in this anonymous environment. Display tags in
their verified order. Human-readable payload names do not authenticate them. -/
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


/-- **The default path** (`Options.defaultPath`): read the closure, resolve `--root` to one
address and name (`Src.AutoHints.resolveRoots`, a pure step; the name is an option of
`compile`), then `Compile.check` and, when an executable is asked for, `Compile.build`:
`compile` exactly. Everything written comes from what they return: `-o` the object `check`'s
artifact holds, `--exe` the executable `build` returned (with `--embed-cert` its trailer),
`--emit-cert` the certificate file `check` accepted, `--signatures` and `--dump-ir` the
artifact. Without `--exe` only `check` runs (the object needs no executable). `none` when
`--root` names several roots: that run takes the sidecar-free multi-root path below. -/
def defaultPlan? (o : Options) (limits : Ix.Kernel.Admission.Limits) :
    ExceptT Failure IO (Option Plan) := do
  let some closure := o.closure | failure .usage (cliErr "cli.args" "no closure")
  let (bytes, tRead) ← phase .usage (timed (readBin closure))
  let env ← phase .declined (lift fun _ =>
    (Recheck.decodeEnvAt bytes limits).mapError fun m => { stage := .ingress, code := "decode", message := m })
  let chosen ← phase .usage (lift fun _ =>
    (Src.AutoHints.resolveRoots env o.roots).mapError fun m => cliErr "cli.root" m)
  let #[(target, name)] := chosen | return none
  let opts : Compile.Options :=
    { rc := o.rc.toCompile, kind := if o.machine then .machine else .plain, layout := o.layout
      kernelLimits := limits, name }
  let t0 ← IO.monoMsNow
  -- `Compile.check` keeps its ingested input to itself, so naming an `assert.*` refusal's
  -- source constants ingests the closure again (refusals only).
  let c ← compileStep fun _ => (Compile.check bytes target opts).mapError fun e =>
    if e.code.startsWith "assert." then
      match Compile.ingressAs bytes target opts.name opts.kernelLimits with
      | .ok inp => nameOrigins inp e
      | .error _ => e
    else e
  let tCheck := (← IO.monoMsNow) - t0
  if let some l := Src.Table.wordHintLine c.wordHints then IO.eprintln l
  let a := c.replay.artifact
  let mut outputs : Array Output := #[]
  let mut stdout : Array String := #[]
  let mut trapAllowed := false
  if let some f := o.out then outputs := outputs.push { path := f, bytes := a.object }
  let level := o.effectiveCertLevel
  if let some f := o.exe then
    let out ← compileStep fun _ => Compile.build target opts c
    let params := Compile.paramsOf opts.kind out.claim.arity
    let (t, _, _, sc?) ← compileStep fun _ => checkAtLevel level
      (fun _ => checkShapeGroundOrT c.inp c.replay params out.claim.options.kind out.claim.target
        (dataResults := false))
      (fun _ => checkShapeOrT c.replay params opts.kind)
    trapAllowed := t
    let shapeBytes := (sc?.map Shape.Codec.encode).getD ByteArray.empty
    let (exeBytes, certInfo?) ← if o.embedCert then do
        let verifyFn := fun b =>
          (Exe.Cert.verifyExeBytesCertified level b none none limits).map (·.verified)
        let (file, paySz, claim) ← embedOutput bytes opts c out limits
          (verify := verifyFn) (certMode := o.certMode) (certLevel := level) (trapAllowed := t)
          (shapeBytes := shapeBytes)
        pure (file, some (paySz, claim))
      else pure (out.exe, none)
    outputs := outputs.push { path := f, bytes := exeBytes, executable := true }
    if let some (_, claim) := certInfo? then stdout := stdout.push (claimLine claim)
    stdout := stdout.push <| qualifyNoEmbed o.noEmbedCert
      (certStatusLine level (viaDefaultExe := true) trapAllowed
        (objectTheorem := o.embedCert || !trapAllowed))
    if o.stats then
      let sizes := match certInfo? with
        | some (paySz, _) => s!"core {out.exe.size}, .ix.cert {paySz}, "
        | none => ""
      stdout := stdout.push s!"executable: {exeBytes.size} bytes ({sizes}object text \
        {a.backend.encoded.text.size}), stack {o.layout.stack} bytes, region {o.layout.region} bytes"
  else
    let arity := (a.roots.head?.map (·.params)).getD 0
    let params := Compile.paramsOf opts.kind arity
    let (wordGrounded, t, d, r, _) ← compileStep fun _ => wordRouteDecision level
      (checkWordRoute c.inp c.replay target)
      (checkAtLevel level
        (fun _ => checkShapeGroundOrT c.inp c.replay params opts.kind target true)
        (fun _ => checkShapeOrT c.replay params opts.kind))
    trapAllowed := t
    compileStep fun _ => match groundedOutputRefusal level d r with
      | some e => .error e
      | none => .ok ()
    stdout := stdout.push (if wordGrounded then wordArgsStatusLine else
      certStatusLine level (trapAllowed := trapAllowed) (dataResult := d)
        (dataReads := r) (scalarObject := true)
        (strResult := d && Compile.root0StrResult c.replay.artifact.src))
  if let some n ← ExceptT.mk (pure (tierCheck o a.backend.program)) then IO.eprintln n
  if let some l := assertsLine c.inp a then stdout := stdout.push l
  stdout := stdout.push (requiresLine a.backend.program)
  if let some f := o.emitCert then outputs := outputs.push { path := f, bytes := c.cert }
  if let some f := o.signatures then
    outputs := outputs.push { path := f, bytes := ((signaturesJson a).pretty ++ "\n").toUTF8 }
  for l in o.dumps do
    stdout := stdout.push s!"== {l} =="
    stdout := stdout.push (dump a l)
  if o.rc == .auto then stdout := stdout.push s!"rc policy: {policyLine c}"
  if o.stats then
    stdout := stdout.push (envelopeLine c.inp)
    stdout := stdout.push s!"kernel: accepted {c.inp.kernel.acc.records.length} records, \
      {c.inp.kernel.acc.decls.size} logical declarations and {c.inp.kernel.acc.tier.length} tier constants, \
      within ingress"
    stdout := stdout.push s!"auto-hints: {c.inp.hints.proposals.size} proposals (derived by compile)"
    let cert := checkedCert c
    stdout := stdout.push s!"time: read {tRead} ms, compile {tCheck} ms (ingress with the kernel's \
      acceptance, the producer, the certificate checker and the seed-closure check)"
    stdout := stdout.push s!"certificate: {c.cert.size} bytes; {cert.table.resolve.length} table entries, \
      {cert.relevance.nodes.length} annotated terms, {cert.mid.steps.length} middle-end steps, \
      {cert.alloc.length} allocations, {cert.frames.length} frame layouts"
    stdout := stdout.push s!"claim: policy {repr c.policy}, role table {c.roleTable}, target {target}"
    for l in statsLines a (some c.alloc) do stdout := stdout.push l
    for d in c.wordHints do stdout := stdout.push s!"hint: {d.message}"
  pure (some { outputs, stdout })

/-- Run the proved direct-object grounding gates (`IxCC.Compile.CellsDirect`) for
`ixcc compile --nat-cells -o OUT.o` (at `--grounded`, without `--exe`). Checks the exact
theorem hypotheses of `checkGroundReplayCells{Ext,AExt,AStr,ExtW}{,_opt}_direct`
(`dataResShapeB` / `strResShapeB` / `dataResShapeBW`) and fails closed on any mismatch. -/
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

/-- Pure certified counted-cells compiler/replayer: produces (or decodes) a `CellsCert` /
`CellsOptCert` (for either plain-argv or `--stdin`), enforces `DefAsserts` and written
`@borrowed`/`@unique` contracts via `Recheck.DefAsserts.{runCellsWithReading,
runOptCellsWithReading,checkCellsWithReading,checkOptCellsWithReading}`, and when `o.exe` is
requested builds the cells ELF and self-verifies either as a self-contained grounded Mode `0x03`
`.ix.cert` image (`verifyCellsExeBytesGrounded` / `verifyCellsExeBytesGroundedBytes`) or as a
replay-only trailed/core executable (`verifyCells{Opt,}{Trailed,}ExeBytes` / `buildCellsBytesExe`).
When `o.exe.isNone && o.out.isSome && !o.stdin` at `--grounded`, runs the proved direct-object
grounding gates (`IxCC.Compile.CellsDirect`). -/
def compileCellsCertifiedCore (o : Options) (cfg : Config) (inp : Input)
    (certBytes? : Option ByteArray)
    (envBytes : ByteArray := ByteArray.empty)
    (eqBytes : ByteArray := ByteArray.empty)
    (certRoots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err (ByteArray × RcReplay.CellsArtifact × Option ByteArray × Bool ×
      Option CompileClaim × Option IxCC.Correct.Abi × Option String) := do
  let groundedExe :=
    o.command == "compile" && o.effectiveCertLevel == .grounded && o.embedCert && o.exe.isSome
  let cfgStart :=
    if groundedExe then
      { Config.forInput { names := certRoots } inp with
        isa := some (o.isa.getD .base), requireIsa := o.isa }
    else cfg
  let (cfgUsed, lib, certBytes, art, isOpt) ← match certBytes? with
    | some certBytes => do
      let lib ← Recheck.NatLib.prepare inp
      let cfg' := cfgStart.forInput lib.input
      match Recheck.Codec.cellsRouteOf? certBytes with
      | some .cells =>
        let cert ← RcReplay.decodeCells certBytes
        let art ←
          if o.stdin then do
            let a ← RcReplay.runCellsBytes cfg' lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd a cert
            pure a
          else
            Recheck.DefAsserts.runCellsWithReading cfg' lib.input.program
              lib.input.kernel.rd cert lib.entries lib.nUser lib.diags
        pure (cfg', lib, certBytes, art, false)
      | some .cellsOpt =>
        let cert ← RcReplay.decodeCellsOpt certBytes
        let art ←
          if o.stdin then do
            let a ← RcReplay.runOptCellsBytes cfg' lib.input.program cert lib.entries lib.nUser lib.diags
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd a cert
            pure a
          else
            Recheck.DefAsserts.runOptCellsWithReading cfg' lib.input.program
              lib.input.kernel.rd cert lib.entries lib.nUser lib.diags
        pure (cfg', lib, certBytes, art, true)
      | none =>
        throw { stage := .cert, code := "cert.parse",
                message := "not a counted-cells certificate file" }
    | none =>
      if o.stdin then
        if o.opt then
          withRetry cfgStart fun cfgAttempt => do
            let (lib, cert, art) ← RcReplay.produceOptCellsBytesPrepared cfgAttempt inp
            Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd art cert
            pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCellsOpt cert, art, true)
        else
          withRetry cfgStart fun cfgAttempt => do
            let (lib, cert, art) ← RcReplay.produceCellsBytesPrepared cfgAttempt inp
            Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd art cert
            pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCells cert, art, false)
      else if o.opt then
        withRetry cfgStart fun cfgAttempt => do
          let (lib, cert, art) ← RcReplay.produceOptCellsPrepared cfgAttempt inp
          Recheck.DefAsserts.checkOptCellsWithReading lib.input.kernel.rd art cert
          pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCellsOpt cert, art, true)
      else
        withRetry cfgStart fun cfgAttempt => do
          let (lib, cert, art) ← RcReplay.produceCellsPrepared cfgAttempt inp
          Recheck.DefAsserts.checkCellsWithReading lib.input.kernel.rd art cert
          pure (cfgAttempt.forInput lib.input, lib, RcReplay.encodeCells cert, art, false)
  if o.exe.isSome then
    if groundedExe then
      if lib.nUser != 1 then
        throw { stage := .cert, code := "ground.multiroot",
                message := s!"the grounded level covers single-root builds only, \
                  got {lib.nUser} roots" }
      let isaNonBase ← match o.isa with
        | none | some .base => pure false
        | some .modern => pure true
        | some .avx512 =>
          throw { stage := .exe, code := "exe.isa",
                  message := "Mode 0x03 grounded .ix.cert supports only --isa base or \
                    --isa modern, not --isa avx512" }
      if o.stdin then
        let scStdinOk (sc : SrcShape.Cert) : Bool :=
          SrcShape.certOkT art.src sc &&
          Exe.Cert.cellsBoolEnumOkB art.src sc &&
          Exe.Cert.cellsEntriesShapeOkB art.src sc lib.entries &&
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
        let (shipped, claim) ← Exe.Cert.buildCellsGroundedBytesExe inp certRoots isOpt isaNonBase
          certBytes art o.layout envBytes eqBytes shapeBytes
        let vg ← Exe.Cert.verifyCellsExeBytesGroundedBytes shipped none none limits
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
              Exe.Cert.cellsBoolEnumOkB art.src scScalar &&
              Exe.Cert.cellsEntriesShapeOkB art.src scScalar lib.entries then
            scScalar
          else
            SrcShape.Produce.produceAllT art.src (art.src.roots.map (·.2))
        let shapeBytes := Shape.Codec.encode sc
        let (shipped, claim) ← Exe.Cert.buildCellsGroundedExe inp certRoots isOpt isaNonBase
          certBytes art o.layout envBytes eqBytes shapeBytes
        let vg ← Exe.Cert.verifyCellsExeBytesGrounded shipped none none limits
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
    let typedCert : Exe.Cert.CellsGroundedCert ←
      if isOpt then .opt <$> RcReplay.decodeCellsOpt certBytes
      else .unopt <$> RcReplay.decodeCells certBytes
    let directLine ← (checkCellsDirectObject lib.input cfgUsed lib typedCert art isOpt limits).mapError
      withCellsDirectHint
    pure (certBytes, art, none, isOpt, none, none, some directLine)
  else
    pure (certBytes, art, none, isOpt, none, none, none)

/-- Pure certified counted-cells executable verifier: checks either a `.ix.cert`-trailed cells
ELF (when `certBytes? = none`) or a bare core cells ELF paired with an external counted-cells
certificate (`certBytes? = some certBytes`). -/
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
  let ((isStdin, isOpt, claim, abi, layout, rootNames, art, coreSize, payloadSize, objectSize),
      tVerify) ← phase .rejected (timed (lift fun _ => do
    let (_, payloadBytes) ← (X86.Exe.Cert.extractTrailer exeBytes).mapError fun e =>
      { stage := .exe, code := "exe.cert.trailer", message := e.render }
    let payload ← Exe.Cert.CellsGroundedPayload.decode payloadBytes
    if payload.isStdin then
      let vg ← Exe.Cert.verifyCellsExeBytesGroundedBytes exeBytes extEnv? none limits
      pure (true, vg.isOpt, vg.claim, vg.abi, vg.layout, vg.rootNames, vg.art,
        vg.coreSize, vg.payloadSize, vg.objectSize)
    else
      let vg ← Exe.Cert.verifyCellsExeBytesGrounded exeBytes extEnv? none limits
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
        s!"the executable's claim names environment root {claim.env}, \
          not {e} (--expect-env)")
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

/-- `verify-exe`, the kernel under `limits`. -/
def verifyPlan (o : Options) (limits : Ix.Kernel.Admission.Limits) : ExceptT Failure IO Plan := do
  let some f := o.verifyExe | failure .usage (cliErr "cli.args" "no executable given")
  let (exeBytes, tRead) ← phase .usage (timed (readBin f))
  if o.natCells then
    let isMode03 :=
      o.cert.isNone &&
      match X86.Exe.Cert.extractTrailer exeBytes with
      | .ok (_, payloadBytes) =>
        (Exe.Cert.CellsGroundedPayload.stripHeader? payloadBytes).isSome
      | .error _ => false
    if isMode03 then
      return (← verifyMode03Plan o limits exeBytes tRead)
    if o.effectiveCertLevel == .grounded then
      failure .rejected (Exe.err "exe.cert.level"
        "verify-exe --nat-cells requires a Mode 0x03 grounded .ix.cert executable \
          (pass --replay-only to verify a replay-only counted-cells executable)")
    if o.closure.isNone then
      failure .usage (cliErr "cli.args"
        "verify-exe --nat-cells requires --closure FILE for non-Mode-0x03 executables")
    if o.expectTarget.isSome || o.expectEnv.isSome then
      failure .usage (cliErr "cli.args"
        "--expect-target and --expect-env apply only to grounded Mode 0x03 .ix.cert executables")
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
  if o.cert.isNone && (Exe.Cert.peekCellsGroundedPayload? exeBytes).isSome then
    if o.effectiveCertLevel == .shaped then
      failure .rejected (Exe.err "exe.cert.level"
        "shape-only mode refuses Mode 0x03 grounded counted-cells executables (use --grounded)")
    return (← verifyMode03Plan o limits exeBytes tRead)
  let extEnv? ← phase .usage (match o.closure with
    | some cf => some <$> readBin cf
    | none => pure none)
  let (vc, tVerify) ← phase .rejected (timed (lift fun _ =>
    Exe.Cert.verifyExeBytesCertified o.effectiveCertLevel exeBytes extEnv? none limits))
  let v := vc.verified
  let req := v.requiredIsa
  if let some t := o.isa then
    unless req.within t do
      failure .rejected (Exe.err "exe.isa"
        s!"the executable requires {req.render}, beyond the --isa {isaName t} requirement")
  if let some t := o.expectTarget then
    unless v.claim.target == t do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names target {v.claim.target}, not {t} (--expect-target)")
  if let some e := o.expectEnv then
    unless v.claim.env == e do
      failure .rejected (Exe.err "exe.cert.expect"
        s!"the executable's claim names environment root {v.claim.env}, not {e} (--expect-env)")
  let kindStr := match v.exeKind with | .plain => "plain" | .machine => "machine" | .bytes => "stdin"
  let roleTable := match v.claim.roleTable with
    | some r => toString r
    | none => "none (an unbound environment)"
  let exeHash := Ixon.Address.blake3Pure exeBytes
  let mut out := #[s!"executable verified: kind {kindStr}, target {v.claim.target}, policy {repr v.claim.policy}, \
      arity {v.claim.abiArity}, core {v.coreSize} bytes, .ix.cert {v.payloadSize} bytes, \
      object {v.objectSize} bytes (blake3 {v.claim.elfHash}; object-hash), \
      elf {exeBytes.size} bytes (blake3 {exeHash})",
    s!"digests: object-hash {v.claim.elfHash}, elf-blake3 {exeHash}",
    s!"environment: root {v.claim.env}, role table {roleTable}"]
  if o.expectTarget.isNone then
    out := out.push "warning: no expected target supplied. Check --expect-target against an independent pin."
  if o.expectEnv.isNone then
    out := out.push "warning: no expected environment supplied. Check --expect-env against an independent pin."
  if let some abi := vc.abi? then out := out ++ abiLines abi
  else out := out.push "ABI: no grounded ABI established"
  if v.certMode == X86.Exe.Cert.modeSuccinct then
    if let some ch := v.coreHash? then
      out := out.push s!"cert-mode: 0x02 (replay-backed envelope, cert-level {v.certLevel.render}, no succinct proof), \
        core-hash {ch}, envelope-hash {X86.Exe.Cert.envelopeHashOf exeBytes}"
    if let some m := v.metrics? then
      out := out.push s!"metrics: code {m.codeBytes} bytes, static-cost {m.staticCost}, \
        max-stack {m.maxStackBytes} bytes, elf {m.elfBytes} bytes, policy-tier {m.policyTier}"
  out := out.push (certStatusLine vc.enforcedLevel (trapAllowed := vc.trapAllowed))
  out := out.push s!"requires: {req.render}"
  if o.stats then
    out := out.push s!"layout: stack {v.layout.stack} bytes, region {v.layout.region} bytes, unauthenticated root names {repr v.rootNames}"
    out := out.push s!"time: read {tRead} ms, verify {tVerify} ms"
  pure { stdout := out }

/-! ## Modular pipeline & subcommand extension hooks -/

/-- Modular compiler-pipeline extension points for verification, post-object analysis, and
target-specific checks. Defaults run the standard certified pipeline (`checkCert`, no-op
post-object hook). -/
structure PipelineHooks where
  /-- Certificate verifier (override to plug in split/memoized back-half rechecking). -/
  verifyCert : Config → Input → ByteArray → Except Err (CliCert × Artifact) :=
    fun cfg inp certBytes => checkCert cfg inp certBytes
  /-- Optional post-object static verification pass (e.g., constant-time analysis), returning
  status lines to append to stdout. -/
  postObjectCheck : Artifact → Except Err (Array String) := fun _ => .ok #[]

/-! ## What `compile` and `check-cert` compute, as one pure function -/

/-- An `--embed-cert` executable together with the evidence that the executable verifier at
`level`, under the run's kernel limits, accepted these very bytes
(`Exe.Cert.verifyExeBytesCertified`, what `verify-exe` runs). -/
structure Embedded (limits : Ix.Kernel.Admission.Limits)
    (level : X86.Exe.Cert.CertLevel) where
  bytes : ByteArray
  placement : X86.Exe.Placement
  coreSize : Nat
  payloadSize : Nat
  claim : CompileClaim
  verified : ∃ vc, Exe.Cert.verifyExeBytesCertified level bytes none none limits = .ok vc

/-- The executable `compile --exe` writes: with `--embed-cert` the trailered file the executable
verifier accepted at `level`, otherwise the core `Exe.build`, `Exe.buildMachine` or
`Exe.buildBytesFor` returned. -/
inductive ExeOut (limits : Ix.Kernel.Admission.Limits)
    (level : X86.Exe.Cert.CertLevel) where
  | embedded (e : Embedded limits level)
  | core (bytes : ByteArray) (placement : X86.Exe.Placement)

def ExeOut.bytes {limits : Ix.Kernel.Admission.Limits}
    {level : X86.Exe.Cert.CertLevel} : ExeOut limits level → ByteArray
  | .embedded e => e.bytes
  | .core b _ => b

def ExeOut.placement {limits : Ix.Kernel.Admission.Limits}
    {level : X86.Exe.Cert.CertLevel} : ExeOut limits level → X86.Exe.Placement
  | .embedded e => e.placement
  | .core _ p => p

/-- `--embed-cert` under the executable verifier `verify`: the certified executable of `a`
(`Exe.Cert.buildCertifiedExe`, or its mode `0x02` envelope), its claim binding the policy
`Exe.Cert.policyOfArtifact` gives (a refusal by its recheck is a rejection, never a weaker label),
returned only once `verify` has accepted the very bytes to be written and returned the claim,
cert mode and level built. -/
def embedCertifiedWith (verify : ByteArray → Except Err Exe.Cert.VerifiedExeCertified)
    (cfg : Config) (inp : Input) (rootSelection : List String) (cc : CliCert)
    (certBytes : ByteArray) (a : Artifact) (kind : X86.Exe.Cert.ExeKind) (layout : X86.Exe.Layout)
    (envBytes eqBytes : ByteArray) (certMode : UInt8) (certLevel : X86.Exe.Cert.CertLevel)
    (trapAllowed : Bool) (shapeBytes : ByteArray) :
    Except Failure { b : Exe.Cert.BuiltCertifiedExe // ∃ vc, verify b.bytes = .ok vc } := do
  let route := cc.route
  let policy ← stepE .rejected
    (if kind == .bytes then Exe.Cert.policyOfArtifactBytes cfg inp a cc.routeCert
     else Exe.Cert.policyOfArtifact cfg inp a cc.routeCert)
  let isaModern := cfg.isa == some .modern
  let built ← stepE .declined
    (if certMode == X86.Exe.Cert.modeSuccinct then
      Exe.Cert.buildCertifiedExeMode02 inp rootSelection policy route certBytes a kind layout envBytes
        eqBytes
        (certLevel := certLevel) (trapAllowed := trapAllowed) (shapeBytes := shapeBytes)
        (isaModern := isaModern)
    else
      Exe.Cert.buildCertifiedExe inp rootSelection policy route certBytes a kind layout envBytes eqBytes
        (certLevel := certLevel) (trapAllowed := trapAllowed) (shapeBytes := shapeBytes)
        (isaModern := isaModern))
  match hv : verify built.bytes with
  | .error e => failE (classify .rejected e) e
  | .ok vc =>
    let v := vc.verified
    unless v.claim == built.claim && v.certMode == built.certMode && v.certLevel == certLevel &&
        (certLevel == .replayOnly || vc.trapAllowed == (trapAllowed || kind == .bytes)) do
      failE .rejected (Exe.err "exe.cert.claim"
        "the executable verifier returned another claim, cert mode, cert level, or route than the \
          one built")
    pure ⟨built, vc, hv⟩

/-- `--embed-cert`: `embedCertifiedWith` under the executable verifier at `certLevel`
(`Exe.Cert.verifyExeBytesCertified`, what `verify-exe` runs). -/
def embedCertified (cfg : Config) (inp : Input) (rootSelection : List String) (cc : CliCert)
    (certBytes : ByteArray) (a : Artifact) (kind : X86.Exe.Cert.ExeKind) (layout : X86.Exe.Layout)
    (envBytes eqBytes : ByteArray) (limits : Ix.Kernel.Admission.Limits)
    (certMode : UInt8) (certLevel : X86.Exe.Cert.CertLevel)
    (trapAllowed : Bool) (shapeBytes : ByteArray) :
    Except Failure (Embedded limits certLevel) := do
  let ⟨built, hv⟩ ← embedCertifiedWith
    (fun b => Exe.Cert.verifyExeBytesCertified certLevel b none none limits)
    cfg inp rootSelection cc certBytes a kind layout envBytes eqBytes certMode certLevel trapAllowed
    shapeBytes
  pure { bytes := built.bytes, placement := built.placement,
         coreSize := built.coreSize, payloadSize := built.payloadSize, claim := built.claim,
         verified := hv }

/-- The standalone executable requested by `--exe`: `--embed-cert` (`embedCertified`, its
trailer recording the trap-allowing route when `trapAllowed` and shipping the shape certificate
`shapeBytes`), else the core of a `--machine`,
`--stdin` or plain executable. -/
def buildExecutable (o : Options) (cfg : Config) (inp : Input) (certRoots : List String)
    (cliCert : CliCert) (certBytes : ByteArray) (a : Artifact) (bytes eqBytes : ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (trapAllowed : Bool)
    (shapeBytes : ByteArray) :
    Except Failure (ExeOut limits o.effectiveCertLevel) := do
  if o.embedCert then
    let exeKind : X86.Exe.Cert.ExeKind :=
      if o.machine then .machine else if o.stdin then .bytes else .plain
    .embedded <$> embedCertified cfg inp certRoots cliCert certBytes a exeKind o.layout bytes eqBytes
      limits o.certMode o.effectiveCertLevel trapAllowed shapeBytes
  else if o.machine then
    let L : X86.Exe.Machine.Layout := { stack := o.layout.stack, region := o.layout.region }
    let ⟨_, exe⟩ ← stepE .declined (Exe.buildMachine a L)
    pure (.core exe.checked.bytes exe.checked.plan.placement)
  else if o.stdin then
    let ⟨_, exe⟩ ← stepE .declined (Exe.buildBytesFor a o.layout (allowArr := cliCert.isPlainRc))
    pure (.core exe.checked.bytes exe.checked.plan.placement)
  else
    let ⟨_, exe⟩ ← stepE .declined (Exe.build a o.layout)
    pure (.core exe.bytes exe.plan.placement)

/-- Everything `compile` and `check-cert` compute after reading their inputs, `level` being the
certification level the options enforce: an embedded executable in `exe` was accepted by the
executable verifier at that level, which is never lower than the options ask for. -/
structure Compiled (limits : Ix.Kernel.Admission.Limits)
    (level : X86.Exe.Cert.CertLevel) where
  certBytes : ByteArray
  cliCert : CliCert
  artifact : Artifact
  outcomes : Option (List Xv.Alloc.Outcome)
  policy : Option String
  hints : Array Src.Diag
  postLines : Array String
  /-- The status line of the certification level enforced (`compile` only). -/
  status : Option String
  exe : Option (ExeOut limits level)
  /-- Notes for standard error, in order. -/
  notes : Array String

/-- **What `compile` and `check-cert` compute**, as a pure function of the options, the
ingested input and the bytes read: the certificate file (`--cert`'s, or produced by the `--rc`
policy choice, with the inline-budget retry), its acceptance by the certificate checker
(`hooks.verifyCert`) and the seed-closure check, the shape and grounding checks of the
level the options enforce (`Options.effectiveCertLevel`; a refusal declines the build, never
lowers the level), the executable (`buildExecutable`) and the tier check. `compilePlan` only
reads the inputs before it and prints and writes after it; `-o` writes `artifact.object`,
`--exe` writes `exe`'s bytes. -/
def compileCore (o : Options) (limits : Ix.Kernel.Admission.Limits) (hooks : PipelineHooks)
    (cfg : Config) (inp : Input) (bytes eqBytes : ByteArray) (certRoots : List String)
    (certBytes? : Option ByteArray) : Except Failure (Compiled limits o.effectiveCertLevel) := do
  -- a root whose caller would pass a closure has no meaningful caller: refused
  -- before anything is produced (every producer refuses it too, `produceClosures`)
  if o.command == "compile" then stepE .declined (checkFnParams cfg.names inp.program)
  -- Every compilation mode produces a self-contained certificate file, then verifies it with
  -- `hooks.verifyCert` and `Compile.seedClosure`.
  let produceRun := fun (cfg : Config) => show Except Failure _ from do
    let (certBytes, outcomes, policy, hints) ←
      match certBytes? with
      | some b => pure (b, none, none, #[])
      | none =>
        let (certBytes, outcomes, policy, hints) ← stepE .declined
          (if o.stdin then produceCertBytes o.opt o.rc cfg inp else produceCertWith o.opt o.rc cfg inp)
        pure (certBytes, some outcomes, policy, hints)
    let (cliCert, a) ← stepE .rejected
      (if o.stdin then checkCertBytes cfg inp certBytes else hooks.verifyCert cfg inp certBytes)
    for (target, _) in inp.program.roots do
      stepE .rejected (Compile.seedClosure inp target cliCert.base.table limits)
    pure (certBytes, cliCert, outcomes, policy, a, hints)
  let (certBytes, cliCert, outcomes, policy, a, hints) ←
    if certBytes?.isNone then withRetry cfg produceRun else produceRun cfg
  let postLines ← stepE .rejected (hooks.postObjectCheck a)
  let mut notes : Array String := #[]
  if let some l := Src.Table.wordHintLine hints then notes := notes.push l
  let mut status : Option String := none
  let mut trapAllowed := false
  let mut shapeBytes := ByteArray.empty
  let mut dataResult := false
  let mut dataReads := false
  let mut wordGrounded := false
  if o.command == "compile" then
    let lvl := o.effectiveCertLevel
    match lvl with
    | .grounded =>
      let rc := cliCert.routeCert
      if a.roots.length != 1 then
        failE .declined (withLevelHint lvl (Exe.err "ground.multiroot"
          s!"the grounded level (the default) covers single-root builds only, got {a.roots.length} roots"))
      let shapePolicy : CompilePolicy := if cliCert.isPlainRc then .plainRc else .immortal
      let some (target, _) := inp.program.roots.head?
        | failE .declined (Exe.err "exe.cert.root" "ingested program has no root")
      if o.stdin then
        -- the standard-input shape check is `certOkT`, which allows a trap; the grounding
        -- (`checkArtifactGroundedBytesRc`) runs the trap-free decisions
        let shipped := Shape.Codec.encode (Exe.Cert.produceShapeBytes a)
        let sc ← stepLevel lvl (Exe.Cert.checkArtifactShapeBytes shipped a)
        let _ ← stepLevel lvl (Exe.Cert.checkArtifactGroundedBytesRc inp shapePolicy target rc a sc)
        trapAllowed := true
        shapeBytes := shipped
      else
        let exeKind : X86.Exe.Cert.ExeKind := if o.machine then .machine else .plain
        let arity := (a.roots.head?.map (·.params)).getD 0
        let (wg, t, d, r, sc?) ← stepE .declined (wordRouteDecision lvl
          (if o.exe.isNone then checkArtifactWordRoute inp shapePolicy target exeKind rc a
            else none)
          (checkAtLevel lvl
            (fun _ => checkArtifactShapeGroundOrT cfg inp shapePolicy target exeKind arity rc a
              (dataResults := o.exe.isNone))
            (fun _ => checkArtifactShapeOrT shapePolicy exeKind arity a)))
        wordGrounded := wg
        trapAllowed := t
        dataResult := d
        dataReads := r
        shapeBytes := (sc?.map Shape.Codec.encode).getD ByteArray.empty
        if let some e := groundedOutputRefusal lvl d r then failE .declined e
      status := some (if wordGrounded then wordArgsArtStatusLine else
        certStatusLine .grounded (trapAllowed := trapAllowed)
        (dataResult := dataResult) (dataReads := dataReads)
        (strResult := dataResult && Compile.root0StrResult a.src)
        (objectTheorem := if o.exe.isSome then o.embedCert else !o.stdin)
        (scalarObject := o.exe.isNone))
    | .shaped =>
      let shapePolicy : CompilePolicy := if cliCert.isPlainRc then .plainRc else .immortal
      if o.stdin then
        let shipped := Shape.Codec.encode (Exe.Cert.produceShapeBytes a)
        let _ ← stepLevel lvl (Exe.Cert.checkArtifactShapeBytes shipped a)
        trapAllowed := true
        shapeBytes := shipped
        status := some (certStatusLine .shaped (trapAllowed := true))
      else
        let exeKind : X86.Exe.Cert.ExeKind := if o.machine then .machine else .plain
        if a.roots.length == 1 then
          let arity := (a.roots.head?.map (·.params)).getD 0
          let (t, sc) ← stepLevel lvl (checkArtifactShapeOrT shapePolicy exeKind arity a)
          trapAllowed := t
          shapeBytes := Shape.Codec.encode sc
          status := some (certStatusLine .shaped (trapAllowed := t))
        else
          let _ ← stepLevel lvl (Exe.Cert.checkAllRootsShape shapePolicy a)
          status := some (certStatusLine .shaped)
    | .replayOnly =>
      status := some (certStatusLine .replayOnly)
  let exe ← match o.exe with
    | some _ => some <$> (buildExecutable o cfg inp certRoots cliCert certBytes a bytes eqBytes limits
      trapAllowed shapeBytes)
    | none => pure none
  if o.command == "compile" then
    if let some n ← tierCheck o a.backend.program then notes := notes.push n
  pure { certBytes, cliCert, artifact := a, outcomes, policy, hints, postLines, status, exe, notes }

/-- `compile` and `check-cert`, the kernel under `limits`: read the inputs, run `compileCore`,
then print and write what it returned. -/
def compilePlan (o : Options) (limits : Ix.Kernel.Admission.Limits)
    (hooks : PipelineHooks := {}) : ExceptT Failure IO Plan := do
  if o.noEmbedCert then
    IO.eprintln "ixcc: note: --no-embed-cert: the executable carries no certificate and no \
      end-to-end claim"
  if o.checkCt then
    IO.eprintln "ixcc: note: --check-ct is experimental: its result is advisory and not covered by \
      the certificate, the claim or the .ix.cert trailer"
  if o.splitRecheck then
    IO.eprintln "ixcc: note: --split-recheck is experimental: its result is advisory and not covered \
      by the certificate"
  -- The unoptimized single-root sidecar-free path delegates directly to `Compile.check`/`build`.
  if o.defaultPath then
    if let some plan ← defaultPlan? o limits then return plan
  let (bytes, eqBytes, inp, tRead, tIngress, autoStats?, certRoots) ← phase .declined do
    let some closure := o.closure | throw (cliErr "cli.args" "no closure")
    let (bytes, tRead) ← timed (readBin closure)
    let ((inp, nProps, tAutoMs, eqBytes), tIngress) ← timed (ingressAuto bytes o.roots limits o.embedCert)
    pure (bytes, eqBytes, inp, tRead, tIngress, some (nProps, tAutoMs), inp.names)
  let cfg := { Config.forInput {} inp with isa := some (o.isa.getD .base), requireIsa := o.isa }
  if o.natCells then
    if o.dumps.contains "natcells" then
      IO.println (← phase .declined (lift fun _ => Recheck.NatCells.dumpCells cfg inp))
    -- Fast uncertified benchmark path when replay-only and no certificate or trailer is requested.
    let isFastUncert := o.command == "compile" && o.effectiveCertLevel == .replayOnly &&
      o.opt && !o.stdin && o.cert.isNone && o.emitCert.isNone && (o.exe.isNone || !o.embedCert)
    if isFastUncert then
      -- The uncertified staging route runs no assertion checker, so a closure that asserts
      -- anything is refused rather than compiled with its assertions unchecked.
      unless (inp.kernel.rd.assertsMap inp.program).toList.isEmpty do
        failure .declined { stage := .rt, code := "assert.route",
                            message := "--nat-cells uncertified staging route checks no definition \
            assertions (@[no_rc], @[no_alloc], @[in_place], @[unboxed]); omit --no-embed-cert \
            or pass --emit-cert / --grounded to check assertions" }
      let p ← phase .declined (lift fun _ => withRetry cfg fun cfg =>
        Recheck.NatCells.produceObject cfg inp)
      let mut outputs : Array Output := #[]
      if let some f := o.out then outputs := outputs.push { path := f, bytes := p.backend.object }
      if let some f := o.exe then
        let bytes ← phase .declined (lift fun _ => Recheck.NatCells.buildExe p o.layout)
        outputs := outputs.push { path := f, bytes, executable := true }
      return { outputs, stdout := #["certification: none (--nat-cells: uncertified staging route; \
        no certificate, no replay)", requiresLine p.backend.program] }
    let certBytes? ← match o.cert with
      | some f => some <$> phase .usage (readBin f)
      | none => pure none
    let failKind := if o.cert.isSome then Outcome.rejected else Outcome.declined
    let (certBytes, art, exeBytes?, isOpt, claim?, abi?, directStatus?) ← phase failKind (lift fun _ =>
      compileCellsCertifiedCore o cfg inp certBytes? bytes eqBytes certRoots limits)
    let mut outputs : Array Output := #[]
    if let some f := o.emitCert then outputs := outputs.push { path := f, bytes := certBytes }
    if let some f := o.out then outputs := outputs.push { path := f, bytes := art.object }
    if let (some f, some eb) := (o.exe, exeBytes?) then
      outputs := outputs.push { path := f, bytes := eb, executable := true }
    let routeName := if isOpt then "cells-opt" else "cells"
    let kindTag := if o.stdin then " stdin" else ""
    let mut stdout : Array String := #[]
    if let some cl := claim? then stdout := stdout.push (claimLine cl)
    if let some abi := abi? then stdout := stdout ++ abiLines abi
    let certLine :=
      if o.command == "check-cert" then
        s!"certification: replay-only (counted-cells {routeName}{kindTag} certificate verified)"
      else if o.exe.isSome && o.embedCert && o.effectiveCertLevel == .grounded then
        s!"certification: grounded (counted-cells {routeName}{kindTag}; mode 0x03 .ix.cert self-verified)"
      else if o.exe.isSome && o.embedCert then
        s!"certification: replay-only (counted-cells {routeName}{kindTag}; .ix.cert trailer self-verified)"
      else if let some ds := directStatus? then
        ds
      else
        s!"certification: replay-only (counted-cells {routeName}{kindTag} replay verified)"
    stdout := stdout.push certLine
    if o.command == "check-cert" then
      stdout := stdout.push
        "warning: check-cert --nat-cells is replay-only (skips grounding, checkSeedClosure, \
          checkCanonicalRelevance, and NatLib gates); for grounded verification run: \
          ixcc verify-exe FILE --expect-target ADDR --expect-env ADDR"
    stdout := stdout.push (requiresLine art.backend.program)
    return { outputs, stdout }
  let certBytes? ← match o.cert with
    | some f => some <$> phase .usage (readBin f)
    | none => pure none
  let (r, tCompile) ← timed (ExceptT.mk (IO.lazyPure fun _ =>
    (compileCore o limits hooks cfg inp bytes eqBytes certRoots certBytes?).mapError
      fun f => { f with err := nameOrigins inp f.err }))
  for n in r.notes do IO.eprintln n
  let a := r.artifact
  let certBytes := r.certBytes
  let cliCert := r.cliCert
  let mut outputs : Array Output := #[]
  let mut stdout : Array String := r.postLines
  if let some l := r.status then
    stdout := stdout.push (qualifyNoEmbed o.noEmbedCert l)
  if o.command == "check-cert" then stdout := stdout.push checkCertStatusLine
  if let some f := o.out then outputs := outputs.push { path := f, bytes := a.object }
  if let (some f, some exe) := (o.exe, r.exe) then
    outputs := outputs.push { path := f, bytes := exe.bytes, executable := true }
    if let .embedded e := exe then stdout := stdout.push (claimLine e.claim)
    if o.stats then
      let p := exe.placement
      match exe with
      | .embedded e =>
        stdout := stdout.push s!"executable: {e.bytes.size} bytes (core {e.coreSize}, .ix.cert {e.payloadSize}, \
          object text {p.textSize}, shell {p.shellSize}), \
          stack {o.layout.stack} bytes, region {o.layout.region} bytes"
      | .core b _ =>
        stdout := stdout.push s!"executable: {b.size} bytes (object text {p.textSize}, shell {p.shellSize}), \
          stack {o.layout.stack} bytes, region {o.layout.region} bytes"
  -- exactly the file that was verified
  if let some f := o.emitCert then outputs := outputs.push { path := f, bytes := certBytes }
  if let some f := o.signatures then
    outputs := outputs.push { path := f, bytes := ((signaturesJson a).pretty ++ "\n").toUTF8 }
  for l in o.dumps do
    stdout := stdout.push s!"== {l} =="
    stdout := stdout.push (dump a l)
  if o.command == "check-cert" then
    stdout := stdout.push "No executable was checked. Use verify-exe to check executable bytes."
    stdout := stdout.push s!"certificate accepted: object {a.object.size} bytes, text {a.backend.encoded.text.size} bytes, \
      exports {a.roots.map (·.symbol)}"
  if let some p := r.policy then stdout := stdout.push s!"rc policy: {p}"
  if let some l := assertsLine inp a then stdout := stdout.push l
  stdout := stdout.push (requiresLine a.backend.program)
  if o.stats then
    stdout := stdout.push (envelopeLine inp)
    stdout := stdout.push s!"kernel: accepted {inp.kernel.acc.records.length} records, \
      {inp.kernel.acc.decls.size} logical declarations and {inp.kernel.acc.tier.length} tier constants, \
      within ingress"
    if let some (nProps, tAuto) := autoStats? then
      stdout := stdout.push s!"auto-hints: {nProps} proposals in {tAuto} ms"
    let cert := cliCert.base
    let producer := if o.cert.isSome then "certificate read and run" else "produce and run"
    stdout := stdout.push s!"time: read {tRead} ms, ingress {tIngress} ms (the kernel's acceptance included), \
      {producer} {tCompile} ms"
    stdout := stdout.push s!"certificate: {certBytes.size} bytes; {cert.table.resolve.length} table entries, \
      {cert.relevance.nodes.length} annotated terms, {cert.mid.steps.length} middle-end steps, \
      {cert.alloc.length} allocations, {cert.frames.length} frame layouts"
    if cliCert matches .zeroRcOpt _ | .plainRcOpt _ then
      stdout := stdout.push "lir.opt: enabled (certified OptReplay; covered by certificate replay)"
      for l in Lir.Opt.auditLines a.lowered.program do stdout := stdout.push l
    if o.splitRecheck then
      stdout := stdout.push "split-recheck: enabled (Recheck.Split per-function back-half rechecker)"
    for l in statsLines a r.outcomes do stdout := stdout.push l
    for d in r.hints do stdout := stdout.push s!"hint: {d.message}"
  pure { outputs, stdout }

/-- Construct `PipelineHooks` from parsed CLI `Options` (`--split-recheck`, `--check-ct`). -/
def hooksOfOptions (o : Options) : PipelineHooks :=
  { verifyCert :=
      if o.splitRecheck then fun cfg inp certBytes => checkCertSplit cfg inp certBytes
      else fun cfg inp certBytes => checkCert cfg inp certBytes
    postObjectCheck :=
      if o.checkCt then checkArtifactCt else fun _ => .ok #[] }

/-- Dispatch a parsed core `Command` to its plan builder. -/
def dispatchPlan (o : Options) (limits : Ix.Kernel.Admission.Limits)
    (hooks : PipelineHooks := hooksOfOptions o) : ExceptT Failure IO Plan :=
  match Command.ofString? o.command with
  | some .verifyExe => verifyPlan o limits
  | some .compile | some .checkCert => compilePlan o limits hooks
  | none => failure .usage (cliErr "cli.args" s!"unknown command {o.command}")

/-- `compile`, `check-cert`, and `verify-exe`, the kernel under `limits`: everything computed
(`dispatchPlan`), then written all or nothing (`commit`) and printed. A failure writes nothing,
removes only the outputs this run newly created (`removeOutputs`) and leaves the files that
existed before it (`existingOutputs`) untouched. -/
def executeWith (o : Options) (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (hooks : PipelineHooks := hooksOfOptions o) : ExceptT Failure IO Unit := do
  let preExisting ← existingOutputs o
  let plan ← tryCatch (dispatchPlan o limits hooks)
    fun f => do removeOutputs o preExisting; throw f
  commit plan.outputs.toList preExisting
  for l in plan.stdout do IO.println l

/-- `executeWith`, its failure as its error alone. -/
def execute (o : Options) (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    ExceptT Err IO Unit :=
  ExceptT.adapt Failure.err (executeWith o limits)

/-- The kernel's limits: the flags (the last of each), else the `IX_KERNEL_*` variables, else
IxCC's decoder caps (`Src.KernelFront.defaultLimits`, depth 16,384). -/
def settingsOf (o : Options) : IO (Except String Ix.Kernel.Host.Resolved) :=
  Ix.Kernel.Host.resolveIO Src.KernelFront.defaultLimits fun s => (o.kernel.reverse.find? (·.1 == s)).map (·.2)

/-- The limit an error is a decline by (`Recheck.kernelLimitCode`). -/
def limitOfCode (code : String) : Option Ix.Kernel.Admission.Resource :=
  [Ix.Kernel.Admission.Resource.records, Ix.Kernel.Admission.Resource.blobs,
    Ix.Kernel.Admission.Resource.totalBytes, Ix.Kernel.Admission.Resource.recordBytes,
    Ix.Kernel.Admission.Resource.recordUnivNodes, Ix.Kernel.Admission.Resource.depth,
    Ix.Kernel.Admission.Resource.levelBudget].find?
    (kernelLimitCode · == code)

/-- Why `thread-exe` is refused: it links a worker object that no certificate replay checked,
and `thread-exe verify` checks headers only (it neither re-checks the code nor refuses a
writable and executable segment). The library (`IxCC.Cli.Thread`) stays available to tests. -/
def threadExeRefusal : String :=
  "thread-exe is not available: it links a worker object that no certificate replay checks, and its verifier checks headers only"

/-- Pre-dispatch table for self-contained subcommands that manage their own option parsing
and exit codes. `thread-exe` / `threads` / `--threads` are refused (exit 2,
`threadExeRefusal`). -/
def dispatchExternalSubcommand? (cmd : String) (_rest : List String) : Option (IO UInt32) :=
  match cmd with
  | "thread-exe" | "threads" | "--threads" => some do
    IO.eprintln s!"ixcc: {threadExeRefusal}"
    return Outcome.usage.exitCode
  | _ => none

/-- The command line; the exit code (the module's table): 0, 1 declined, 2 a usage error, 3
rejected, 4 an internal error, 6 a decline by a kernel limit (with one more line naming the
setting). -/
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
    IO.eprintln s!"ixcc: {e}\n{usage}"
    return Outcome.usage.exitCode
  | .ok o =>
    let preExisting ← existingOutputs o
    try
      let settings ← match ← settingsOf o with
        | .ok s => pure s
        | .error e => IO.eprintln s!"ixcc: {e}\n{usage}"; return Outcome.usage.exitCode
      if let some h := Ix.Kernel.Host.header settings then IO.eprintln s!"ixcc: {h}"
      match ← (executeWith o settings.limits).run with
      | .ok () => return 0
      | .error f =>
        IO.eprintln s!"ixcc: {f.err.render}"
        match limitOfCode f.err.code with
        | some r =>
          IO.eprintln s!"ixcc: {Ix.Kernel.Host.declineMessage settings r}"
          return Ix.Kernel.Host.exitDeclined
        | none => return f.outcome.exitCode
    catch e =>
      try IO.eprintln s!"ixcc: internal error: {e}" catch _ => pure ()
      removeOutputs o preExisting
      return Outcome.internal.exitCode

end IxCC.Cli

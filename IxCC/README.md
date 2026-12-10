# IxCC

The certified compiler of [ix](../README.md), implemented in Lean 4. It
compiles Ixon v5, ix's content-addressed Lean kernel terms, to x86-64. The
goal is end-to-end certification for two back ends, grounded in Ixon and the
certified kernel IxCK: native x86 code that competes with Lean → Clang, and
Aiur, first through a fixed evaluator circuit that runs IxCC's source
evaluator inside a proof system ([end-to-end certification](docs/end-to-end.md)).
IxCC is the project's Lean namespace.

The design combines three ideas:

- **Explicit contracts.** Ixon binders and results record usage,
  ownership, locality and borrowing. The compiler honours them exactly, and
  may prove stronger guarantees where a checker certifies them. They drive
  erasure, reference counting, borrowing and in-place reuse.
- **Kernel-anchored correctness.** Compiled results are meant to equal the
  claimed constant's value in every strong model of the environment the
  certified kernel accepts, with that acceptance and the faithfulness of the
  compiled source to the kernel's reading as premises discharged by proofs.
  Recursion and library replacements go through kernel-checked equation
  theorems.
- **Untrusted heuristics, proved checkers.** Register allocation, reference-
  count placement, inlining and relevance analysis are proposals validated by
  proved checkers, with checked fallbacks.

## Status

Release 0.5.0 (Lean `4.34.1`, `0` native externs in `docs/trusted-externs.json`,
`9,437` proof + `641` grounding + `339` target-statement exact axiom fences in
`nix/ci-coverage.json`, `202/202` `RootUse` capstones in
`IxCCTranslate/Tools/box/RootUse.lean.in`). The Phase 1 scalar pipeline, general
plain-RC compiler (`Rt.Rc.Gen` + proved ownership checker `Own.Plain.checkOwned`),
closed-world defunctionalisation (P8), monomorphic unboxed scalar arrays, Phase B
`IxMP` certified numeric library (with `IxMP.Natural.mul` dispatched to
Karatsuba/Toom-3 `mulFast`), standalone executables (`--exe`, `--machine`,
`--stdin`), Route D `IxCCCorrect.Ep1Bridge` + standalone certified EP1 STARK
verifier ELF (`34.76 ms` median verification via `OuterCompiled.verifyEp1BalancedCompiled`),
and the certified-kernel front end (`Src.KernelFront`) are implemented, from Src
through register allocation and the Lir RC runtime to ELF (`--rc auto|on|off`).
`Recheck.sound`, `Recheck.RcReplay.soundUnified`, `Recheck.OptReplay.runOpt_sound`,
`Recheck.BigNatReplay.run_sound`, `Compiler.compileHints_sound`, `CompileClaim`,
`Ring0` (`verifyRing0Sip_sound`), and `IxCCCorrect.Ep1Bridge.endToEnd_bytes_of*`
prove the accepted recheck, replay, and claim-verification paths correct
relative to the source evaluator (and grounded in `IxCK.Kernel.Model` via
`IxCCGrounding` and `IxCCCorrect`). The plan for the shared spine is in the
[certification design](docs/certification-design.md).

**What compiles today.** First-order and closed-world higher-order (via P8
defunctionalisation, inlining and specialisation) Lean programs over `Nat`
(63-bit tagged scalars or arbitrary-precision via `--bignat` and Phase B `IxMP`
`mulFast`), fixed-width words (`UInt8`–`UInt64`, `USize`), inductive types,
monomorphic unboxed arrays and `ByteArray` (`--exe --stdin`), with recursion
through equation theorems. Memory is immortal or general plain reference counting
(constructors of up to 254 scanned fields). Roots take up to five `Nat`
arguments (or a single `ByteArray` from standard input under `--exe --stdin`, or
a numeric state machine under `--exe --machine`) and return a `Nat`, an
enumeration, or a first-order constructor tree. General strings and arbitrary
host IO remain outside the certified fragment.

**What is proved.** An accepted object refines the source evaluator on the
checked source program, unless that source goes wrong (gets stuck, traps or
returns a value its type does not read back), under the x86, loader and
driver assumptions of the [trust ledger](docs/trusted-extern-ledger.md). That
the checked source, which the front end builds from the certificate, is
semantically faithful to the ingested program is not proved, and neither is
that it means the Lean definition.

**Running a compiled program.** `ixcc compile --exe` writes a standalone static
Linux executable, with no C compiler, C library, linker or driver: IxCC lays
out the file and its start-up shell itself, for roots of `Nat` parameters with
a `Nat` or field-less result. The test suites run objects the same way, as
executables IxCC writes with a test shell that serves a host in Lean, so no gate
runs a compiled program through C; C remains in the tree only as test harnesses
for the system linker's acceptance of relocatable objects and for the
processor differential. `ixcc compile --exe --machine` writes a numeric state
machine instead, run by a generic shell that parses and renders nothing: the
program parses its arguments and renders its output in Lean compiled with it
(`lib/IxccExe.lean`). `ixcc compile --exe --stdin` compiles a `ByteArray → …` root reading all of
standard input (`X86.Exe.Bytes.shell`), covered across all four certified replay
paths (zero-RC/immortal, plain-RC, and `--opt` twins) and verifiable via
`ixcc check-cert --stdin --cert FILE` as well as `ixcc verify-exe`. The
standalone certified Endpoint 1 STARK verifier ELF
(`Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled`) compiles via
`--exe --stdin --rc on --opt --embed-cert` (`34.76 ms` median verification) and
connects to CertiFRI's 124-bit soundness theorem through Route D
`IxCCCorrect.Ep1Bridge` ([EP1 bridge](docs/ep1-bridge.md)).
The production shells are trusted code until they are proved,
and effects are planned in stages
([standalone executables](docs/standalone-executables-design.md)).

**What the command line covers.** `ixcc compile` writes only what its
certificate replay has verified, all outputs together or none (a failed run
removes the files it would have replaced), and exits 1 for a declined program,
2 for a usage error, 3 for a certificate or artifact that failed a check and
4 for an internal error. `--exe --embed-cert` writes an executable only once
`verify-exe`'s verifier accepts it; `ixcc verify-exe FILE --expect-target ADDR
--expect-env ADDR` checks that the claim is for that target and environment.
All compilation modes are now covered by certificate replay (`--uncertified`
has been retired): `--rc on|auto` replays unified 12/12 RC array semantics
(`Recheck.RcReplay.runUnified`), `--opt` replays validated `Lir` SSA
optimization (`Recheck.OptReplay`, `"ixcc/opt-cert/1"` and `"ixcc/rc-opt-cert/1"`),
and `--bignat` (with or without `--opt`) replays certified arbitrary-precision
`Nat` compilation (`Recheck.BigNatReplay`, `"ixcc/bignat-cert/1"`), all with
certified provenance notes, `--emit-cert`/`check-cert`, `--exe --embed-cert`
(Mode `0x01` and `0x02`), and `verify-exe`
([the command line](docs/compiler-design.md#the-command-line-fails-closed)).

The [roadmap](docs/roadmap.md) states the fragment exactly, plans the way to
end-to-end certification for both back ends, and keeps the decision register.
Main includes:
- the scalar and general plain-RC compiler (`Compiler.Proof`, `CompileClaim`,
  `Ring0`), certificate rechecker (`Recheck`, `Recheck.RcReplay`,
  `Own.Plain.checkOwned`), P8 defunctionalisation, proof fences and native
  suites;
- [Ixon v5 ingress](docs/ixon-v4.md) and the certified-kernel front end
  (`Src.KernelFront`, through ix's `IxCK` package, with certified N5
  `IxCK.Resource.check` mode gate (`IxCK/Resource/Audit.lean`: `DefaultOk`,
  `ReadsRespectErasure`, `CheckSound`) and L3b `IxCK.Host.Limits`);
- the grounding library (`IxCCGrounding`, SP-1 in progress);
- the x86 target model with its certified
  [encoder](docs/x86-encoded-instructions.md) and
  [stream/ELF layer](docs/x86-stream-objects.md), plus standalone executables
  (`X86.Exe`).

The legacy Aiur bytecode model (`IxCC/Aiur`, `IxCC/Vendor`), IxCC's private v4
resource port (`Ixon/V3/Resource`, `Src/Resource`), and 18 obsolete pre-Gen RC
proof modules have been retired as part of the Ixon v5 migration.

The earlier pipeline, the Ixby backend and their measurements are on branch
`jcb/ixby-archive` of the pre-merge `argumentcomputer/Compilatr.ix` repository.

## Build and check

`IxCC` lives in ix under `IxCC/`, as its own Lake package (`«ix-cc»`, Lean
`4.34.1`, `0` native externs). It requires the `IxCK` package beside it
(`../IxCK`, importing the Ixon v5 codec, role vocabulary, executable certified
kernel, resource mode checker, host limits, and—for `IxCCGrounding` and
`IxCCCorrect` only—the kernel's model statement) and `Blake3.Pure`, and nothing
of ix's root package. ix's root `flake.nix` builds it and exposes its **4
required Nix checks** (`ixcc-cli`, `ixcc-lib`, `ixcc-proofs`,
`ixcc-trusted-extern-ledger` in `nix/checks.nix`):

```sh
nix build .#ixcc                   # production library
nix run .#ixcc -- --help           # the compiler's command line
nix build .#checks.x86_64-linux.ixcc-proofs  # one required check (docs/ci.md)
nix develop -c lake build          # local development build, from IxCC/
```

Nix finds ix's `flake.nix` from inside `IxCC/`. `lean-toolchain` must equal
ix's, and the Nix inputs are ix's `flake.lock`; the trust ledger records
both. CI runs every `ixcc-*` check from `.github/workflows/ixcc.yml`. See
[development and validation](docs/development-plan.md) for individual checks
and build troubleshooting.

## Documentation

Start with the [documentation guide](docs/README.md):
- [Roadmap](docs/roadmap.md): mission, milestones, benchmark rungs and the decision register.
- [End-to-end certification](docs/end-to-end.md): the theorems for the x86 and Aiur back ends, and what each trusts.
- [Compiler design](docs/compiler-design.md): the pipeline and its correctness boundary.
- [Trust ledger](docs/trusted-extern-ledger.md): remaining assumptions.

Pre-alpha research software: interfaces, encodings, and hashes may change
without notice.

## License

Dual-licensed under [Apache 2.0](../LICENSE-APACHE) and [MIT](../LICENSE-MIT),
as is the rest of ix.

# Trusted-extern ledger

<!-- GENERATED DETERMINISTICALLY BY `check-trusted-externs --sync` (`IxCC/IxCC/Tools/TrustLedger.lean`). DO NOT EDIT BY HAND. -->

The machine-readable ledger is [`trusted-externs.json`](trusted-externs.json) (schema v2, last reviewed `2026-12-02`); [`IxCCTests/Scripts/CheckTrustedExterns.lean`](../IxCCTests/Scripts/CheckTrustedExterns.lean) validates it fail-closed and `--sync` regenerates this Markdown view (plus optional canonical `IxON` `E9 12 00 06` pin digest via `--emit-ixon`).

## Summary

| Metric | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.37.1` (`4.37.1`) |
| Native interfaces (`@[extern]` / C FFI) | **0** (`native_interfaces: []`) |
| Project `@[csimp]` theorems | **25** |
| Pure Lean dependencies | **1** |
| Proof-only dependencies | **1** |
| Seed & build trust entries | **4** |
| Specification assumptions | **7** |
| Required checks (`nix/checks.nix`) | **4** (`cli`, `lib`, `proofs`, `trusted-extern-ledger`) |
| Tracked integrity-pinned files | **3451** |
| Repository-pinned files | **1** |
| Locked flake nodes | **16** |
| Pinned CI actions | **3** |
| Canonical pin-listing BLAKE3 (`E9 12 00 06`) | `2d7a831da5ed0f66d0db0ea54e6835f2b0cd17db240bc27f3d03d919566da84b2e3a2238bba87a80447ac30405dcdb3b08436b636f5bc2916f341a8dfc4a1eb9` |

## No native interface

No native interface is recorded (`native_interfaces` is empty). `check-trusted-externs` enforces zero project `@[extern]`, zero C sources in `lakefile.lean`, exact `Blake3.Pure` import/entrypoint restriction, closure hygiene on every pure/proof-only dependency, and `nm -P` link auditing (`--linked`) refusing `rs_blake3_`, `c_blake3_`, `blake3_`, `Blake3.Rust`, and `Blake3.C` symbols in every executable.

## Project `@[csimp]` theorems

| File | Theorem | Replaces | Replacement |
| --- | --- | --- | --- |
| `IxCC/Anf/Shrink.lean` | `runGlobals_eq_fast` | `runGlobals` | `runGlobalsFast` |
| `IxCC/Backend.lean` | `finish_csimp` | `finish` | `finishFast` |
| `IxCC/Cfg/Rc/ArrayInline.lean` | `lowerPublic_eq_fast` | `lowerPublic` | `lowerPublicFast` |
| `IxCC/Cfg/Rc/ArrayInline.lean` | `lowerNative_eq_fast` | `lowerNative` | `lowerNativeFast` |
| `IxCC/Cfg/Rc/ArrayInline.lean` | `inlineProgram_eq_fast` | `inlineProgram` | `inlineProgramFast` |
| `IxCC/Cfg/Rc/ArrayNative.lean` | `verifiedArrLayoutCells_eq_fast` | `verifiedArrLayoutCells` | `verifiedArrLayoutCellsFast` |
| `IxCC/Cfg/Rc/ArrayNative.lean` | `consumeAll_eq_fast` | `consumeAll` | `consumeAllFast` |
| `IxCC/Cfg/Rc/NatCells.lean` | `lowerFunctions_eq_fast` | `lowerFunctions` | `lowerFunctionsFast` |
| `IxCC/Lir/Opt/Check.lean` | `checkFuncWithPlan_eq_fast` | `checkFuncWithPlan` | `checkFuncWithPlanFast` |
| `IxCC/Lir/SplitEdges.lean` | `programSplitCriticalEdges_eq_fast` | `Program.splitCriticalEdges` | `Program.splitCriticalEdgesFast` |
| `IxCC/Lir/SplitEdges.lean` | `funcSplitCriticalEdges_eq_fast` | `splitCriticalEdges` | `splitCriticalEdgesFast` |
| `IxCC/Lir/WellFormed.lean` | `programCheck_eq_fast` | `Program.check` | `Program.checkFast` |
| `IxCC/Lir/WellFormed.lean` | `funcCheckSsa_eq_fast` | `checkSsa` | `checkSsaFast` |
| `IxCC/Src/KernelFront/Accept.lean` | `resourceModeCheckCore_eq_fast` | `resourceModeCheckCore` | `resourceModeCheckCoreFast` |
| `IxCC/X86/BlockSharing.lean` | `shareStep_csimp` | `shareStep` | `shareStepFast` |
| `IxCC/X86/CompactK.lean` | `checkWithStreamK_csimp` | `checkWithStreamK` | `checkWithIndexed` |
| `IxCC/X86/CompactK.lean` | `encodeKWith_csimp` | `encodeKWith` | `encodeWith` |
| `IxCC/X86/ELFWriteK.lean` | `writeCheckedK_csimp` | `writeCheckedK` | `writeChecked` |
| `IxCC/X86/EncodeK.lean` | `encodeK_csimp` | `encodeK` | `encode` |
| `IxCC/X86/Layout/Order.lean` | `Order.check_csimp` | `Order.check` | `Order.checkFast` |
| `IxCC/Xv/Alloc/Apply.lean` | `takeAt_eq_takeAtTR` | `takeAt` | `takeAtTR` |
| `IxCC/Xv/Stacking/Run.lean` | `run_csimp` | `run` | `runFast` |
| `IxCC/Xv/Validate/State.lean` | `insert_eq_insertTR` | `insert` | `insertTR` |
| `IxCC/Xv/Validate/State.lean` | `ofList_eq_ofListTR` | `ofList` | `ofListTR` |
| `IxCC/Xv/Validate/State.lean` | `subset_eq_subsetTR` | `subset` | `subsetTR` |

## Pure Lean dependencies

| ID | Package | Source kind | Imported modules | Closure files | `@[csimp]` | `implemented_by` | `native_decide` |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| `ix-kernel` | `«ix-ck»` | `workspace_path` | `IxCK.Ixon.Canonical`, `IxCK.Ixon.Codec`, `IxCK.Ixon.ModeRead`, `IxCK.Ixon.Types.Modes`, `IxCK.Kernel.Key`, `IxCK.Kernel.Admission.Tier`, `IxCK.Kernel.Cached.CoreC`, `IxCK.Kernel.Ixon.Prelude`, `IxCK.Kernel.Core`, `IxCK.Kernel.DeclCheck`, `IxCK.Kernel.Denotes`, `IxCK.Kernel.Level`, `IxCK.Kernel.Verify.Level`, `IxCK.Host.Limits`, `IxCK.Resource.Check` | 123 | 58 | 4 | 0 |

## Proof-only dependencies

| ID | Package | Importers | Closure files | `closure_blake3` |
| --- | --- | --- | ---: | --- |
| `ix-kernel-proofs` | `«ix-ck»` | `IxCCCorrect`, `IxCCGrounding` | 546 | `c41f4626c32d52499dd7641d0273ef7071c2e8bea95bd4336d4b968eb5fd6b66b74a092f4b1b6e5e36e4874d096b73822879a608e843ec38386e776ad05600d0` |

## Seed, runtime, and build trust

| ID | Status | Version | Owner |
| --- | --- | --- | --- |
| `lean-seed-runtime` | `active-seed` | `4.37.1` | IxCC maintainers |
| `gmp-seed` | `active-seed-runtime` | `6.3.0` | IxCC maintainers |
| `host-c-abi-runtime` | `active-seed-runtime` | `glibc 2.40-66 on the x86_64-linux baseline` | IxCC maintainers |
| `nix-build-supply-chain` | `active-build` | `exact graph pinned by flake.lock` | IxCC maintainers |

## Specification assumptions

| ID | Status | Scope |
| --- | --- | --- |
| `ix-frontend-ixon-v4` | `active-specification` | Pinned ix frontend binary source contracts on the Ixon v4 wire: role-bound ingress (the certified kernel's acceptance of the whole environment) and contract decoding |
| `x86-v0-local-semantics` | `active-specification` | IxCC.X86 typed AST, independent byte decoder, and executable local semantics |
| `x86-v0-e0-encoder` | `discharged-for-certified-emission` | Certified production stream emission; residual unchecked Encode.encode and Encode.Program.encode API results |
| `x86-v0-elf-writer` | `active-system-linker-loader` | Residual unchecked ELF.write results and the system ELF linker/loader; certified serialization and independent interpretation are discharged |
| `x86-phase1-runtime-driver-model` | `active-specification` | Recheck.sound's model of how a compiled object is loaded and called: IxCC.X86.Driver (IxCC/X86/Driver.lean), IxCC.X86.Linked and IxCC.X86.LinkedAt (IxCC/X86/Linked.lean), IxCC.X86.ByteAgree (IxCC/X86/ByteAgree.lean), ObjectEval.call with ELF.symbol? (IxCC/X86/ObjectCall.lean) and Recheck.Artifact.linked (IxCC/Recheck/Linked.lean), against the callers that run compiled objects natively since X1: the native gates' test executables, written by X86.Exe.writeFor with the test shell IxCCTests/Exe/TestShell.lean as their frame and driven by the Lean host (IxCCTests/Exe/Session.lean, IxCCTests/Rt/Native.lean, IxCCTests/Backend/Native.lean, IxCCTests/Rt/Rc/NativeControls.lean, IxCCTests/Rt/Rc/ReuseSupport.lean), and the standalone executable's shell (x86-linux-exe-shell covers its own code); the promoted IxCC.Recheck.RcReplay accepted-object path and its raw-word cx_drop export (IxCC/Recheck/Rc/Linked.lean, IxCC/Cfg/Rc/Public.lean), and the distinct one-initialization IxCC.X86.DriverSession protocol exercised by the reuse session of IxCCTests/Rt/Rc/ReuseSupport.lean |
| `x86-linux-exe-shell` | `discharged-for-plain-shell` | Standalone executables (ixcc compile --exe and ixcc compile --exe --embed-cert / ixcc verify-exe): the plain shell unified onto the dedicated 256-byte shell-stack/scratch layout (IxCC/X86/Exe/Shell.lean, IxCC/X86/Exe/Code.lean: 48 blocks, ~1,010 bytes encoded); the static layout and the driver it gives (IxCC/X86/Exe/Layout.lean); the executable writer, reader and check (IxCC/X86/Exe/Write.lean, Read.lean, Validate.lean); the plain shell and end-to-end process proofs (IxCC/X86/Exe/Plain/Proof/{Spec,Blocks,Report,Parse,Shell}.lean, IxCC/Exe/Plain/Exe.lean); the hardened .ix.cert v1 ELF64 trailer and verify-exe verifier and proofs (IxCC/X86/Exe/Cert.lean, IxCC/Exe/Cert.lean, IxCC/Exe/Cert/Proof.lean); the fragment and refusals (IxCC/Exe.lean); against the Linux x86-64 kernel's ELF loader and the prctl, seccomp, write and exit system calls. Test executables of the native suites (IxCCTests/Exe/TestShell.lean) are untrusted test code covered by x86-phase1-runtime-driver-model. |
| `x86-linux-machine-shell` | `active-specification` | Numeric state machines (ixcc compile --exe FILE --machine): the generic shell, platform code written as typed x86 with the system-call instruction outside the program instruction table (IxCC/X86/Exe/Machine.lean: 38 code blocks and 8 message blocks, 1,059 bytes encoded, the same for every machine but for the layout's constants, its data's address and the step's symbol); its layout and the driver it gives each call (Layout.driverWith); its frame for the executable writer and check (X86.Exe.writeFor, checkFor); the request interface it serves (IxCC/Exe/Machine.lean); the fragment and refusals (IxCC/Exe.lean: Exe.machine, Exe.buildMachine); against the Linux x86-64 kernel's ELF loader and the prctl, seccomp, write and exit system calls. Not covered: the library a machine is compiled with (IxCC/lib/IxccExe.lean), which IxCC compiles like the rest of the program. |

## Repository pins & CI actions

| Repository file | SHA-256 |
| --- | --- |
| `.github/workflows/ixcc.yml` | `881553c78229d04f7e2ccbd9c26a569cb63a3ab8cc4f0046fbd2ef872510d089` |

| CI action | Commit |
| --- | --- |
| `actions/checkout` | `3d3c42e5aac5ba805825da76410c181273ba90b1` |
| `cachix/install-nix-action` | `13d8dd58da0234aa297dedd986986ccb8e7f3e24` |
| `cachix/cachix-action` | `38b082610b782e7e93e209c35fd730d399dee866` |

## Change-control & regeneration

Run from `IxCC/`:

```sh
lake build check-trusted-externs
./.lake/build/bin/check-trusted-externs --sync --emit-ixon plans/ledger-pins.ixon
./.lake/build/bin/check-trusted-externs
```

`--sync` refuses to mask any hygiene violation, extern, unlisted `native_decide`/`@[csimp]`/`implemented_by`, import outside closure, or missing workflow pin. It updates mechanical hashes preserving JSON key order, updates `lean-seed-runtime` from `lean-toolchain`, regenerates this document deterministically, emits optional canonical `IxON` `E9 12 00 06` pin bytes, and re-runs the full fail-closed `audit`.

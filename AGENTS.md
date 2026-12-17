# Ix Repository Guide (`AGENTS.md`)

Concise working rules and invariants for contributors and coding agents.

## 1. Repository Layout & Dependency Boundaries

| Path | Package / Role | Entry / Spec Docstrings |
| --- | --- | --- |
| `IxCK/` | Certified Ixon kernel (`«ix-ck»`, model existence, reader, admission, resource checker) | [IxCK/Kernel.lean](IxCK/Kernel.lean), [IxCK/Kernel/Admission.lean](IxCK/Kernel/Admission.lean), [IxCK/Resource.lean](IxCK/Resource.lean) |
| `Ix/` | CLI (`ix`), Lean→Ixon compiler, sharing, formal STARK/aggr certs | [Ix/HostAdmission.lean](Ix/HostAdmission.lean), [Ix/Sharing/Exact.lean](Ix/Sharing/Exact.lean), [Ix/Cert/Aggr/Recursion.lean](Ix/Cert/Aggr/Recursion.lean) |
| `Aiur/` | Formal Aiur zkDSL, compiler, depth checker, tiling2 exporter | [Aiur/Aiur/Modules.lean](Aiur/Aiur/Modules.lean) |
| `IxVM_A/` | Hand-authored Aiur IxVM (`ixvm-a`) and refinement proofs | [docs/claims.md](docs/claims.md), [Ix/Cert/IxVMBridge/EndToEnd.lean](Ix/Cert/IxVMBridge/EndToEnd.lean) |
| `MultiStark/` | Recursive verifier, aggregation (`aggregation-c`), EP1 `FixedHop` / `CompressWrap`, `tiling_export2` | [docs/stark-parameters.md](docs/stark-parameters.md) |
| `IxCC/` | Certified Ixon→x86-64 ELF compiler (`ixcc`, 0 native externs) | [IxCC/README.md](IxCC/README.md) |
| `IxCCAiur/` | Certified Lean→Formal-Aiur compiler (`ixvm-c`, frontend circuits, E2E proofs) | [IxCCAiur/README.md](IxCCAiur/README.md), [IxCCAiur/IxCCAiur.lean](IxCCAiur/IxCCAiur.lean) |
| `crates/` | Rust prover, verifier, Ixon codec, STARK shrinker, FFI (`ix-ffi`, `stark-shrinker`) | [crates/ixon/src/lib.rs](crates/ixon/src/lib.rs), [crates/ffi/src/lib.rs](crates/ffi/src/lib.rs), [crates/ix-prover/src/lib.rs](crates/ix-prover/src/lib.rs) |
| `docs/` | User, release, CLI, security, and CI guides only | [docs/README.md](docs/README.md) |

Enforced package boundaries (checked by `Scripts/CheckTcbDisjointness.lean` and `IxCC`'s `check-build-graph`):
- **IxCC** depends only on `IxCK` (100 pinned files + proof-only closure) and `Blake3.Pure`; it must never import `Ix.*`, `Blake3.Rust`, or `Blake3.C`.
- **IxVM-A** must never import `IxCC*`; **CLI** must never import `IxVM_A` proof internals.
- **Root `lakefile.lean`** owns `Aiur`, `IxVM_A`, `MultiStark`, `IxCK`, and `Ix`: always invoke `lake env lean` / `lake build` from the **repo root** for those packages (never `lake -d MultiStark`, which clones duplicate dependencies). Use `lake -d IxCC` for `IxCC` and `lake -d IxCCAiur` for `IxCCAiur`.

### IxCC package rules

- **Layout:** Production code lives under `IxCC.<Area>` (pipeline areas in [compiler-design.md](IxCC/docs/compiler-design.md)) and tests under `IxCCTests.<Area>` with their own Lake targets. Production modules never import tests, fixtures, example suites, or axiom-fence aggregators.
- **Factoring:** Keep definitions and executable algorithms apart from large simulation proofs, corpora, and fences, and import the narrowest module, so frequently edited code does not invalidate expensive proofs. Moving a test or theorem preserves its assertions, premises, axiom set, and CI coverage; keep such refactors separate from semantic changes.
- **Build inputs:** Every input IxCC reads stays inside `IxCC/` or is recorded in the [trust ledger](IxCC/docs/trusted-extern-ledger.md). When files move, update Lake roots, Nix source sets, and the ledger in the same change.
- **CI cost:** Build shared artifacts once and reuse them across checks. Required jobs target 30 minutes cold on their runner ([ci.md](IxCC/docs/ci.md)); investigate repeated compilation before raising a timeout.

## 2. Formalization & Soundness Principles

- **Prove about the executed function:** State theorems on the exact function that ships (`verify*`, `check*`, `run*`, `compile*`) and its return value, never on a parallel `Prop` re-description or spec copy. Trusted paths are total and pure (no `partial`, `unsafe`, or unproved `@[implemented_by]`).
- **Remove prover freedom in code:** Enforce a canonical value or a single route in code instead of leaving an advice channel, fallback, or prover-chosen parameter free and adding hypotheses. Every prover-supplied input is bound by the claim hash, canonicalized or rejected by executed code, or quantified over in a capstone whose conclusion does not depend on it.
- **Accept means fidelity:** A capstone concludes a property of the objects the claim's hashes denote, not of whatever state the verifier built. Existential state in a conclusion comes with the executed call that produced it and the hash facts tying it to the claim.
- **Few, visible hypotheses:** Minimize hypotheses and glue layers. No carve-outs inside statement predicates, and nothing hidden in section `variable`s, structure fields, or failure events. An assumption about input is allowed only when the shipped binary evaluates that exact fact on the same path.
- **One copy, one decision:** No twin verifiers, loaders, or detectors, and a decision two components share is computed once. A fast path is justified by measurement and tied to the simple version by one equality or refinement theorem. Tests call the shipped entry point.
- **Fail closed, with no unverified code between proof and verdict:** Unknown variants and partial checks reject with a non-zero exit. A check whose omission would cause a wrong accept lives in the verified function the theorem names; CLI code, scripts, environment variables, and caches only frame bytes.
- **Keep the end-to-end chain and reject vacuity:** Never weaken a conclusion, drop a shipped route from coverage, or add an unsatisfiable hypothesis to make a proof pass. Capstones have non-vacuity witnesses that instantiate their premises (never `let _ := @Thm`), kept in sync with `Scripts/CheckNonVacuityWitnesses.lean` and `Scripts/CheckClaimTheorems.lean`. State security for a named adversary, extractor, or reduction, never as a bare `∃` of one, which is true of every system.
- **Proofs over tests, validators over heuristics:** Tests and negative controls do not replace a proof for all inputs. Prefer an untrusted producer checked by a small proved validator. Every new executed check ships an adversarial fixture and an honest positive one.
- **Repair proofs, not statements:** When a code change breaks a proof, fix the proof; changing a statement or an executed definition must be the stated purpose of the change and named in the commit message. A lemma that is false, or needs an unchecked assumption about prover input, is a finding: stop and report it. A lemma no capstone consumes proves nothing about the binary.
- **Malformed is not empty:** Input that fails to parse, decode or read is rejected, never read as an empty or absent part (no constants, no records, no advice) that the rest of the run then accepts. A statement over parsed input concludes that the input parsed; it does not hold its decode inside an `∃` that a malformed input leaves false.
- **Departures from Lean cite Lean and land with a fixture:** Every check that rejects what Lean v4.34.1 (the pinned `lean-toolchain`) accepts, and every acceptance of what it rejects, cites the Lean kernel source line it matches or departs from (`src/kernel/*.cpp` at the `v4.34.1` tag) and lands with a fixture carrying Lean's own verdict, obtained by running Lean on it. "Verdict-neutral on the corpus" is not evidence that Lean imposes or omits a check. Accepted widenings are listed in `docs/claims.md`.
- **Labels, docs, and pins match reality:** Banners, certification labels, exit codes, and docs claim only what the covering theorem proves, and every divergence from Lean's kernel is listed in `docs/claims.md`. A circuit or ELF change rotates its pins or leaves the gate red; never hand-edit a pin or bypass a gate.

## 3. Proof, Code, and Hygiene Invariants

- **Standard axioms only:** Every certified theorem must depend exclusively on `[propext, Classical.choice, Quot.sound]`. Never introduce `sorry`, custom `axiom`, `native_decide`, `bv_decide`, or a kernel bypass (`debug.skipKernelTC`, `addDeclWithoutChecking`, `addDeclCore`) into production or proof modules.
- **Zero warnings:** Check changed Lean files with `-DwarningAsError=true` and replay new/modified theorem modules with `lake env lean --run Scripts/KernelReplay.lean --worker <Module>`.
- **No unrun claims:** Say "proved", "builds", or "passes" only with that command's output in hand, and report every gate you did not run as skipped, with the reason.
- **Pinned toolchains:** All subpackages must share the exact Lean version in `lean-toolchain` (checked by `lean --run Scripts/CheckSharedLakePins.lean`).
- **Source hygiene:** `Scripts/SourceHygiene.lean` bans retired compiler identifiers and private queue/handoff labels across the tree. Keep comments, docstrings, and docs factual and free of scratch-iteration notes.
- **Never commit scratch artifacts:** Keep temporary files in `/tmp` or gitignored `plans/` directories; never stage multi-GB `fixed.bin` bundles or `.lane/` directories.
- **No local paths:** Tracked files outside `plans/` never name a home directory (`Scripts/CheckNoLocalPaths.lean`). An input outside the repository is an argument or an environment variable, and a test without it says it was skipped.

## 4. Documentation Policy

Documentation goes stale fastest when detached from code. Avoid proliferating standalone `.md` files:
- **In-source docstrings first:** Necessary implementation, architecture, wire-format, and invariant documentation belongs directly in the `.lean` / `.rs` source files as module docstrings (`/-! ... -/`, `//! ...`) or declaration docstrings (`/-- ... -/`, `/// ...`). Do not create new `<Subsystem>/docs/` folders or dangling design memos.
- **Minimal root `docs/`:** Root `docs/` holds only cross-cutting user, CLI, release, security, and CI guides (`install.md`, `quickstart.md`, `cli.md`, `hardware.md`, `claims.md`, `claim-binders.md`, `security.md`, `stark-parameters.md`, `legacy-pairing.md`, `ci.md`, `benchmarking.md`).
- **No archive graveyard:** Do not create `docs/archive/` or branch/checkpoint/experiment logs in git. Update existing live docs or docstrings in place, or delete obsolete ones (git history preserves old snapshots).
- **CI enforcement:** `Scripts/CheckDocs.lean --check-claim-policy` lints relative links, stale paths, and cited Lean declarations across `README.md`, `AGENTS.md`, and `docs/`.

## 5. Essential Verification & Regeneration Commands

Run from the repository root (unless `-d` is specified):

```bash
# Fast static & policy gates
lake env lean --run Scripts/CheckDocs.lean --check-claim-policy
lake env lean --run Scripts/CheckCiFilters.lean
lake env lean --run Scripts/CheckTcbDisjointness.lean
lake env lean --run Scripts/CheckNonVacuityWitnesses.lean --check
lake env lean --run Scripts/CheckFormal.lean --self-test
lake env lean --run Scripts/CheckFormalKeys.lean --self-test
lake env lean --run Scripts/SourceHygiene.lean
lean --run Scripts/CheckSharedLakePins.lean
lean --run Scripts/CheckNoLocalPaths.lean

# Compiled theorem & binder inventory check (after theorem signature edits)
lake -d IxCCAiur env lean -DwarningAsError=true Scripts/CheckClaimTheorems.lean
# Regenerate docs/claim-binders.md after reviewing binder changes:
IX_CLAIM_BINDERS_WRITE=docs/claim-binders.md lake -d IxCCAiur env lean Scripts/CheckClaimTheorems.lean

# Independent kernel replay of a module
lake env lean --run Scripts/KernelReplay.lean --worker <ModuleName>
```

### IxCC Trust Ledger (`IxCC/docs/trusted-externs.json`)

Editing any file in IxCC's tracked surface or its pinned 100-file `IxCK` closure (or `ix-kernel-proofs`) invalidates `IxCC/docs/trusted-externs.json`. Review the diff, then update pins mechanically:

```bash
(cd IxCC && .lake/build/bin/check-trusted-externs --record > /tmp/ixcc-pins.json)
lake env lean --run IxCC/tools/RecordLedgerPins.lean /tmp/ixcc-pins.json IxCC/docs/trusted-externs.json
# If a file in IxCK's 100-file closure changed, record its SHA-256 via --closure «ix-ck»:
#   printf '{"IxCK/Kernel/Key.lean": "%s"}\n' "$(sha256sum IxCK/Kernel/Key.lean | awk '{print $1}')" > /tmp/ixck.json
#   lake env lean --run IxCC/tools/RecordLedgerPins.lean --closure '«ix-ck»' /tmp/ixck.json IxCC/docs/trusted-externs.json
(cd IxCC && .lake/build/bin/check-trusted-externs)
```

### Pinned Keys & Endpoint 1 Multi-Hop (`lean-tiling2-v1`)

- `tools/formal-aiur.keys` pins `ixvm-a`, `ixvm-c`, `ixvm-c-pin`, `verifier`, `aggregation`, `aggregation-c`, six 1-hop `compiled-trace-v1` shrinker keys, and six 4-hop `lean-tiling2-v1` shrinker keys (their outer verifying keys and metadata are in `tools/ep1-tiling2/`, whose `manifest.json` says `"hops": 4`).
- `Scripts/BuildEp1Tiling2Bundle.sh` builds the 4-hop `lean-tiling2-v1` bundle on CPU from an exported `aggregation-c` root (hop 1 is the wide `CompressWrap`; hops 2 and 3 are `FixedHop` circuits at `W=12`, within the `≤ 16` pull-lane limit; outer hop 4 is `W=20`, one narrow shard of at most `2^24` rows and one wide unit; the script passes `--lookup-group-size 4`, while the code default `DEFAULT_TILING2_LOOKUP_GROUP_SIZE` is 3). The bundle itself (`bundle.json`, hop packages, `fixed.bin`) is not committed.
- `lean --run Scripts/VerifyEp1Elf.lean [--profile compact|balanced]` builds and Route-D verifies the standalone key-pinning EP1 verifier ELFs (`Ix/Cert/MultiStark/OuterCompiledPinned.lean`).

## 6. Operational Notes (CPU / High-RAM Hosts)

- **`mimalloc` arena retention in `ix`:** Because `.lake/build/bin/ix` links Lean's `mimalloc` as the global allocator (shared with Rust FFI), multi-hop CPU proving (`ix compress --hops 4`) should set `MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1` so freed hop LDEs are returned to the OS immediately between hops.
- **LDE spilling (`IX_SHRINK_SPILL_DIR`):** Production `lb=4`/`lb=5` proving auto-spills LDEs to `~/.ix/cache/stark-spill`. On high-RAM CPU hosts (e.g. 512 GiB RAM with smaller root disk), pass `IX_SHRINK_SPILL_DIR=none` for `CheckFormalKeys.lean --update-tiling2` and 4-hop `ix compress --hops 4` (note that `v6-zk` preprocessed LDEs use `log_blowup + 1`, doubling preprocessed memory relative to non-ZK).
- **Never bypass verification pins in production:** `--dev-keys` and `ix legacy` exist strictly for development / legacy demonstrations and print a warning that the proof is not a production one. Do not read `theorem: none` as that marker: in 0.5 the default production routes print it too ([claims.md](docs/claims.md)).

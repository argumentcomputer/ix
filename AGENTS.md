# Ix Repository Guide (`AGENTS.md`)

Concise working rules and invariants for contributors and coding agents. For
IxCC-specific rules (trust ledger, Nix build graph, factoring), also read
[IxCC/AGENTS.md](IxCC/AGENTS.md).

## 1. Repository Layout & Dependency Boundaries

| Path | Package / Role | Entry / Spec Docstrings |
| --- | --- | --- |
| `IxCK/` | Certified Ixon kernel (`«ix-ck»`, model existence, reader, admission, resource checker) | [IxCK/Kernel.lean](IxCK/Kernel.lean), [IxCK/Kernel/Admission.lean](IxCK/Kernel/Admission.lean), [IxCK/Resource.lean](IxCK/Resource.lean) |
| `Ix/` | CLI (`ix`), Lean→Ixon compiler, sharing, formal STARK/aggr certs | [Ix/HostAdmission.lean](Ix/HostAdmission.lean), [Ix/Sharing/Exact.lean](Ix/Sharing/Exact.lean), [Ix/Cert/Aggr/Recursion.lean](Ix/Cert/Aggr/Recursion.lean) |
| `Aiur/` | Formal Aiur zkDSL, compiler, depth checker, tiling2 exporter | [Aiur/Aiur/Modules.lean](Aiur/Aiur/Modules.lean) |
| `IxVM_A/` | Hand-authored Aiur IxVM (`ixvm-a`) and refinement proofs | [docs/claims.md](docs/claims.md), [Ix/Cert/IxVMBridge/EndToEnd.lean](Ix/Cert/IxVMBridge/EndToEnd.lean) |
| `MultiStark/` | Recursive verifier, aggregation (`aggregation-c`), EP1 `FixedHop` / `CompressWrap`, `tiling_export2` | [docs/stark-parameters.md](docs/stark-parameters.md) |
| `IxCC/` | Certified Ixon→x86-64 ELF compiler (`ixcc`, 0 native externs) | [IxCC/AGENTS.md](IxCC/AGENTS.md), [IxCC/README.md](IxCC/README.md) |
| `IxCCAiur/` | Certified Lean→Formal-Aiur compiler (`ixvm-c`, frontend circuits, E2E proofs) | [IxCCAiur/README.md](IxCCAiur/README.md), [IxCCAiur/IxCCAiur.lean](IxCCAiur/IxCCAiur.lean) |
| `crates/` | Rust prover, verifier, Ixon codec, STARK shrinker, FFI (`ix-ffi`, `stark-shrinker`) | [crates/ixon/src/lib.rs](crates/ixon/src/lib.rs), [crates/ffi/src/lib.rs](crates/ffi/src/lib.rs), [crates/ix-prover/src/lib.rs](crates/ix-prover/src/lib.rs) |
| `docs/` | User, release, CLI, security, and CI guides only | [docs/README.md](docs/README.md) |

Enforced package boundaries (checked by `Scripts/CheckTcbDisjointness.lean` and `IxCC`'s `check-build-graph`):
- **IxCC** depends only on `IxCK` (100 pinned files + proof-only closure) and `Blake3.Pure`; it must never import `Ix.*`, `Blake3.Rust`, or `Blake3.C`.
- **IxVM-A** must never import `IxCC*`; **CLI** must never import `IxVM_A` proof internals.
- **Root `lakefile.lean`** owns `Aiur`, `IxVM_A`, `MultiStark`, `IxCK`, and `Ix`: always invoke `lake env lean` / `lake build` from the **repo root** for those packages (never `lake -d MultiStark`, which clones duplicate dependencies). Use `lake -d IxCC` for `IxCC` and `lake -d IxCCAiur` for `IxCCAiur`.

## 2. Proof, Code, and Hygiene Invariants

- **Standard axioms only:** Every certified theorem must depend exclusively on `[propext, Classical.choice, Quot.sound]`. Never introduce `sorry`, custom `axiom`, `native_decide`, or `bv_decide` into production or proof modules.
- **Zero warnings:** Check changed Lean files with `-DwarningAsError=true` and replay new/modified theorem modules with `lake env lean --run Scripts/KernelReplay.lean --worker <Module>`.
- **Pinned toolchains:** All subpackages must share the exact Lean version in `lean-toolchain` (checked by `lean --run Scripts/CheckSharedLakePins.lean`).
- **Source hygiene:** `Scripts/SourceHygiene.lean` bans retired compiler identifiers and private queue/handoff labels across the tree. Keep comments, docstrings, and docs factual and free of scratch-iteration notes.
- **Never commit scratch artifacts:** Keep temporary files in `/tmp` or gitignored `plans/` directories; never stage multi-GB `fixed.bin` bundles or `.lane/` directories.

## 3. Documentation Policy

Documentation goes stale fastest when detached from code. Avoid proliferating standalone `.md` files:
- **In-source docstrings first:** Necessary implementation, architecture, wire-format, and invariant documentation belongs directly in the `.lean` / `.rs` source files as module docstrings (`/-! ... -/`, `//! ...`) or declaration docstrings (`/-- ... -/`, `/// ...`). Do not create new `<Subsystem>/docs/` folders or dangling design memos.
- **Minimal root `docs/`:** Root `docs/` holds only cross-cutting user, CLI, release, security, and CI guides (`install.md`, `quickstart.md`, `cli.md`, `hardware.md`, `claims.md`, `claim-binders.md`, `security.md`, `stark-parameters.md`, `legacy-pairing.md`, `ci.md`, `benchmarking.md`).
- **No archive graveyard:** Do not create `docs/archive/` or branch/checkpoint/experiment logs in git. Update existing live docs or docstrings in place, or delete obsolete ones (git history preserves old snapshots).
- **CI enforcement:** `Scripts/CheckDocs.lean --check-claim-policy` lints relative links, stale paths, and cited Lean declarations across `README.md`, `AGENTS.md`, and `docs/`.

## 4. Essential Verification & Regeneration Commands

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

## 5. Operational Notes (CPU / High-RAM Hosts)

- **`mimalloc` arena retention in `ix`:** Because `.lake/build/bin/ix` links Lean's `mimalloc` as the global allocator (shared with Rust FFI), multi-hop CPU proving (`ix compress --hops 4`) should set `MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1` so freed hop LDEs are returned to the OS immediately between hops.
- **LDE spilling (`IX_SHRINK_SPILL_DIR`):** Production `lb=4`/`lb=5` proving auto-spills LDEs to `~/.ix/cache/stark-spill`. On high-RAM CPU hosts (e.g. 512 GiB RAM with smaller root disk), pass `IX_SHRINK_SPILL_DIR=none` for `CheckFormalKeys.lean --update-tiling2` and 4-hop `ix compress --hops 4` (note that `v6-zk` preprocessed LDEs use `log_blowup + 1`, doubling preprocessed memory relative to non-ZK).
- **Never bypass verification pins in production:** `--dev-keys` and `ix legacy` exist strictly for development / legacy demonstrations and print a warning that the proof is not a production one. Do not read `theorem: none` as that marker: in 0.5 the default production routes print it too ([claims.md](docs/claims.md)).

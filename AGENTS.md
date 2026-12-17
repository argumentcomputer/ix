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

## 2. Formalization & Soundness Principles

- **Prove about the executed function, never a parallel spec:** State every theorem directly on the exact executable function that runs in production (`verify*`, `check*`, `run*`, `compile*`) and its actual return value—never on a parallel `Prop`-level re-description or an alternate "spec" copy that can drift from shipped code. Keep trusted paths total and pure (no `partial`, `unsafe`, or unproved `@[implemented_by]`).
- **Remove prover freedom in code instead of proving it harmless:** Every unconstrained advice channel, optional fallback route, or prover-chosen parameter widens both the attack surface and the proof-glue surface. When a canonical value or single route can be enforced in code, enforce it there instead of leaving it free and adding theorem hypotheses.
- **Keep hypotheses and glue minimal:** Minimize external hypotheses on top-level theorems and avoid multi-layer renaming or translation glue where assumptions can hide between layers. Whenever a fast path, cache, or alternate representation is introduced, justify it with measurements and tie it to the simple reference implementation with **one direct equality or refinement theorem**.
- **Preserve end-to-end formalization and reject vacuity:** Changes to verifiers, circuits, or compilers must preserve the end-to-end theorem chain. Never weaken a conclusion, drop a shipped route from coverage, or add vacuous/unsatisfiable hypotheses just to make a theorem typecheck. Pair capstone theorems with concrete non-vacuity witnesses (instantiating premises, never `let _ := @Thm`) and keep axiom fences and binder checks synchronized (`Scripts/CheckNonVacuityWitnesses.lean`, `Scripts/CheckClaimTheorems.lean`).
- **Verify universally over all inputs, not via tests or shell scripts:** Unit tests, fuzzers, and negative controls catch regressions and validate FFI or hardware boundaries, but they do not replace proofs. Prove behavioral invariants for all inputs in Lean; where a boundary cannot be proved universally, state the exact edge cases and assumptions in the declaration docstring and live docs, and prefer Lean tooling over shell/Python scripts.
- **Separate untrusted producers from proved validators:** Prefer proof-carrying / translation-validation architecture (untrusted search, optimization, or advice synthesis checked by a small, total, proved validator) over proving complex heuristics directly.
- **Factor definitions cleanly from heavy proofs:** Keep production modules narrow and free of proof/model imports (`IxCCCorrect`, `Denotes`, axiom fences), exposing small structural unpacking lemmas (`*_parts`) beside the checker and placing large simulation/soundness proofs in dedicated `Proof/` modules with `set_option autoImplicit false`.
- **Keep CLI, labels, and docs honest to the theorem:** Every user-facing banner, certification label, exit code, and doc claim must match the exact theorem that actually covers that execution path—fail closed by default and never present an unproved or weaker mode under a stronger label.

### Boundaries for prover-controlled input

- **Account for every prover-supplied input:** Each input the prover controls (advice channel, hint, load order, optional record, witness, schedule) must be bound by the claim hash, rejected or canonicalized by executed code, or universally quantified in a capstone whose conclusion does not depend on it. A hypothesis that such input is "consistent", "canonical", or "well-formed" is acceptable only when the shipped binary evaluates exactly that fact on the same path.
- **State what accept means about the claimed bytes:** A capstone concludes a property of the objects the claim's hashes denote (fidelity), not merely of whatever state the verifier built (consistency). Every existentially quantified state in a conclusion appears together with the executed call that produced it and the hash facts tying each record to its address.
- **No carve-outs inside statement predicates:** A predicate used in a capstone statement must not exclude cases through a side condition (a lookup being `none`, a flag being `false`, a route not taken), and hypotheses must not hide in section `variable`s, bundled structure fields, or failure events. An uncovered case is either rejected by executed code or is a visible hypothesis recorded in `docs/claim-binders.md`.
- **One decision in one place, one verifier in one copy:** When two components answer the same question (which route, whether a block is special), compute the answer once and pass it. Do not keep alternative copies ("twins") of a verifier, loader, or detector: delete the copy, or tie it to the shipped one with an equality theorem. Tests and negative controls call the shipped entry point (the pinned root), never a twin.
- **Fail closed:** Unknown tags, unhandled variants, missing advice, and partial checks reject with a non-zero exit. Never fall through to a default route, and never report success for a check that covered only part of its input.
- **No unverified code between a proof and a verdict:** A check whose omission would produce a wrong accept (claim binding, key pinning, policy admission, coverage) lives inside the verified function the theorem names. CLI code and scripts only frame bytes; no environment variable, cache record, or flag may substitute a pin on a release verify path.
- **Ship both fixtures with every executed check:** An adversarial fixture (well-formed but malicious input is rejected) and an honest positive fixture (real producer output is accepted), both run through the shipped entry point. A check without the positive fixture can silently reject honest proofs.
- **Name every divergence from the reference:** Where the Ix kernel accepts more than Lean's kernel (an extra definitional equality, a rewritten stored value), or a modeled or optimized representation differs from the plain reading of the bytes, list it in `docs/claims.md` with the theorem that justifies it.

### Proof maintenance

- **Repair proofs, not statements:** When a code change breaks a proof, fix the proof. Do not edit an executed definition, add a hypothesis, or restate a conclusion to get a proof through unless that is the stated purpose of the change; then describe the statement change in the commit message and regenerate `docs/claim-binders.md`.
- **A false lemma is a finding:** If a lemma needed about executed code turns out false, or needs an assumption about prover input that nothing checks, stop and report it with the smallest executed check that would establish it. Do not route around it with a weaker statement.
- **Unused theorems prove nothing about shipped behavior:** A lemma no capstone consumes does not constrain the binary. Wire it into the capstone for its accept path or leave it out.
- **Circuit and ELF changes rotate pins or leave gates red:** A change to a compiled circuit, verifying key, or verifier ELF regenerates its pins with the documented command in the same change, or leaves the pin gate failing and says so. Never hand-edit a pin, manifest, or digest file, and never bypass a pin gate.

## 3. Proof, Code, and Hygiene Invariants

- **Standard axioms only:** Every certified theorem must depend exclusively on `[propext, Classical.choice, Quot.sound]`. Never introduce `sorry`, custom `axiom`, `native_decide`, or `bv_decide` into production or proof modules.
- **Zero warnings:** Check changed Lean files with `-DwarningAsError=true` and replay new/modified theorem modules with `lake env lean --run Scripts/KernelReplay.lean --worker <Module>`.
- **Pinned toolchains:** All subpackages must share the exact Lean version in `lean-toolchain` (checked by `lean --run Scripts/CheckSharedLakePins.lean`).
- **Source hygiene:** `Scripts/SourceHygiene.lean` bans retired compiler identifiers and private queue/handoff labels across the tree. Keep comments, docstrings, and docs factual and free of scratch-iteration notes.
- **Never commit scratch artifacts:** Keep temporary files in `/tmp` or gitignored `plans/` directories; never stage multi-GB `fixed.bin` bundles or `.lane/` directories.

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

# CLI Reference (Ix 0.5.0)

Ix 0.5.0 (Lean `4.34.1`, `ix --version` = `4.34.1|0.5.0`, `ixck --version` = `4.34.1|0.5.0`) exposes three user executables:
- **`ix`** — compiler, `.ix` frontend, kernel/VM checker, prover, aggregator, Endpoint 1 STARK shrinker, verifier, and environment/margin/catalog tooling.
- **`ixck`** — standalone certified kernel checker (`0` prover/CUDA linkage).
- **`ixcc`** — certified x86-64 native ELF compiler (`IxCC/`, `0` native externs).

### Global conventions (`ix`)
- **Store directory:** `--store <dir>` (global flag accepted before or after subcommands; also via `IX_STORE_DIR`) overrides `~/.ix/store`.
- **Output paths & verbosity:** `-o, --out <path>` for output artifacts, `-v, --verbose` for verbose logs.
- **Machine-readable output:** `--json` prints structured JSON to **stdout**; benchmark row file output uses `--bench-out <path>` + `--bench-name <name>`.
- **Backend & aggregation selection:** `--backend ixvm-c|ixvm-a` (default `ixvm-c`, compiled from Ixon); `--aggr-mode fixed|dynamic` (default `fixed` on `ixvm-c` when `aggregation-c` is pinned, `dynamic` on `ixvm-a`).
- **Exit codes:** `0` ok, `1` runtime/verification failure, `2` CLI usage error (plus `ixck`'s documented kernel exit codes `3`/`4`/`5`/`6`/`8`/`9`). All errors and warnings go to `stderr`.

---

## 1. Standalone Kernel Checker: `ixck`

`ixck` links only the certified kernel and minimal CPU support (no prover, no networking, no CUDA).

| Command | Summary |
|---|---|
| `ixck check <file.ixe> [flags]` | Complete bound runs use certified logical or tiered admission. Persist an `IXHC` receipt with `--host-out` or `--host-store`, and `--host-v2` to bind the checker executable, policy and main partition. Selected (`--consts`/`--consts-file`), capped (`--max`), and `--allow-declined` checks give uncertified per-record verdicts. Supports `--json` (stdout summary) and `--bench-out`/`--bench-name`. Exit codes: `0` accepted, `2` usage, `3` kernel reject, `4` whole run without binding, `5` conditional on user axioms, `6` resource limit declined, `8` unsupported declarations without rejects, `9` tier axiom or tier main. See [kernel exit codes](../IxCK/Kernel.lean). |
| `ixck verify-host <addr> <file.ixe> [--statement-file <file.ixhc>]` | Authenticate and replay an `IXHC` receipt under the current specification and local pin policy. Defaults to v1; pass [`--v2`](../Ix/HostAdmission.lean) for v2 under the same executable and resolved limits. Published names are outside replay. |

---

## 2. Core `ix` Commands (15 Top-Level Commands)

### Core workflow (7)

| Command | Summary |
|---|---|
| `ix compile <file.lean> [flags]` | Compile Lean 4 declarations into a canonical, role-bound Ixon `.ixe` artifact using the certified compiler (`Ix.Cert.compileReport`). Supports `--consts`, `--consts-file`, `--local`, `--anon`, `--no-build`, `--equations`/`--no-equations`, `--report`, `--json`, `--bench-out`/`--bench-name`, `-o/--out`. |
| `ix elab <source.ix> [flags]` | Run the native Ix frontend. Emit `Ixon.ElabClaim` (`0xE8 0x0B`) with `--claim-out`, an environment with `-o/--out`, syntax with `--stx-out`, or a JSON summary with `--json`. `--lite` selects E12-lite. `--verify-claim` repeats the native computation and checks commitments only (no typing judgment, no certified frontend circuits). |
| `ix check kernel <file.ixe> [flags]` | Identical alias for `ixck check <file.ixe>` inside `ix`. |
| `ix check vm [flags] [const...]` | Execute claims in the formal Aiur IxVM without proving (`--backend ixvm-c\|ixvm-a`, `--ixe`, `--ixes`, `--claim`, `--jobs`, `--ram-budget`, `--report`, `--bench-out`/`--bench-name`). |
| `ix prove claim [flags] [const...]` | Prove one or more individual claims (`--claim <digest>`, `--ixe <file>`, `--backend ixvm-c\|ixvm-a`, `--gpu-device`, `--max-ram`). |
| `ix prove env <file.ixe> [flags]` | Prove a sharded environment (`--ixes <manifest>`, `--aggregate`, `--out-ixes`, `--assume-binding`, `--binding-proof`, `--lanes`, `--jobs`, `--max-ram`, `--gpu-device`, `--compress` with `--mode stark\|stark-zk`, `--profile compact\|balanced\|fast`, `--hops N`). |
| `ix prove binding <file.ixe> [flags]` | Prove a `Binding` claim asserting that an environment's role table satisfies this build's `Ix.SpecDigest` (`-o/--out`, `--json`, `--backend ixvm-c\|ixvm-a`, `--max-ram`). |
| `ix aggregate [flags] [proof...]` | Fold proved shards or subtrees into a single root proof (`--ixe`, `--ixes`, `--ixc <catalog-dir>`, `--binding-proof`, `--aggr-mode fixed\|dynamic`, `--plan-only`, `--subtree`, `--structural-above`, `--wrap-root`). |
| `ix compress [flags] <root-proof>` | Shrink an aggregate `CheckEnv` or `Catalog` root into a compact Endpoint 1 STARK (`IXSTARK6` v3, zero trusted setup). Flags: `--mode stark\|stark-zk` (default `stark`, transparent), `--profile compact\|balanced\|fast` (default `compact`, `ULTRA_COMPACT_400KB_ZK`: `lb=4, q=55, qpow=30`; `balanced`: `q=58, qpow=28`; `fast`: `q=62, qpow=24`), `--hops <N>` (default: pinned multi-hop `lean-tiling2-v1` ladder, ~400 KiB; `--hops 1` for fast ~5 MiB `compiled-trace-v1`), `--tiling2-bundle <dir>`, `--spill-dir <dir>`, `--gpu-device N`, `--dev-keys`, `--json`. |
| `ix verify [flags] <proof...>` | Verify direct, aggregate, catalog, dynamic-link, or shrunk `IXSTARK6` v3 STARK proofs under fail-closed claim policy (see §4). Accepts zero legacy pairing flags. |

### Resource namespaces (6)

| Command | Summary |
|---|---|
| `ix env <pack\|merge\|addr\|name>` | Environment & store utilities: `pack` (single-root store bundle or `--consts`/`--consts-file` extraction), `merge` (`-o/--out` union of `.ixe` / `--ixc`), `addr` (constant name → 64-hex BLAKE3), `name` (address → Lean name). All support `--json`. |
| `ix shard <split\|refine\|graph\|claims>` | Partitioning & manifest workflows: `split` (partition `.ixe` for host RAM/GPU budgets or `--shards N`), `refine` (split heavy shards in-process), `graph` (dependency DOT/JSON), `claims` (inspect shard claims). |
| `ix claim <check\|check-env\|contains\|reveal\|eval\|catalog\|binding>` | Build and persist canonical `Ix.Claim` records in the store and print their 64-hex BLAKE3 digest (all 7 subcommands support `--json`). |
| `ix tree <canonical\|env>` | Build and persist canonical Merkle trees (`Ix.AssumptionTree`) in the store (`--json`). |
| `ix margin <export\|prove\|verify>` | Curate ≤ 256-constant canonical export tables and generate/verify **257-byte** (`≤ 262 B`) Merkle inclusion proofs (see §3). |
| `ix catalog <assemble\|verify\|info>` | Assemble (`-o/--out`), verify, and inspect multi-toolchain `.ixc` proof catalogs (`--json`). |

### Scoped non-production groups (2)

| Command | Summary |
|---|---|
| `ix dev <subcommand>` | Developer, diagnostic, benchmarking, and P2P tools (see §6): `bench`, `codegen`, `validate-lean`, `diff`, `decompile`, `compile-export`, `net {serve, put, get}`. |
| `ix legacy <subcommand>` | Legacy BN254/BLS12-381 KZG/PLONK pairing demonstrations — **not supported in production** (see §5): `setup`, `aiur-key`, `aiur-check`, `aiur-chain-key`, `run-stages`, `compress`, `verify`. |

---

## 3. Amortized Margin Proofs: `ix margin`

`ix margin` operates on sorted canonical Merkle trees bound to a committed `CheckEnv` root:

| Subcommand | Wire format & budget | Key flags |
|---|---|---|
| `ix margin export` | Canonical JSON table of ≤ 256 constants (depth ≤ 8); optionally persists `Ix.AssumptionTree` into the store | `--ixe <file>` + `--consts` / `--consts-file` (or `--leaves <hex,...>`), `--max <1..256>`, `--root <hex>`, `--proof <agg-proof>`, `-o/--out <file.json>`, `--no-store`, `--json` |
| `ix margin prove <target>` | Path-only: `[index:1B][siblings:depth×32B]` = **257 B** for 256 constants (`≤ 262 B`). With `--embed-leaf` (≤ 128 constants, depth ≤ 7): `[index:1B][leaf:32B][siblings:depth×32B]` = **257 B** (`≤ 262 B`). | `--table <file.json>` (or `--ixe`/`--leaves`), `--embed-leaf`, `-o/--out <file.ixmp>`, `--json` |
| `ix margin verify <proof>` | Decodes raw binary file or hex string and checks canonical Merkle inclusion | `--root <hex>` / `--proof <agg-proof>` / `--table <file.json>`, `--leaf <hex>` or `--const <name>` (`--ixe` or `--table`), `--embed-leaf`, `--json` |

---

## 4. `ix verify` Safety Gates and Verification Modes

### Verifier backend selection
- **Default:** Dual agreement of the Lean verifier (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`), pure-Lean production verifier (`Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction`), and Rust verifier against keys pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys). For shrunk `IXSTARK6` v3 outer proofs, `ix verify` runs CertiFRI's strict compact Lean verifier `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict` (`rejectInactivePreprocessed := true`, discharging Option B `MixedCompact` fixed-activity checks live) alongside the Rust shrinker verifier.
- **`--ixvm-vk <vk>` / `--aggr-vk <vk>`:** Pure-Lean production path — loads no `.ixa` artifact and invokes **no Rust verifier** for batch verification (key must match `tools/formal-aiur.keys`). When `--aggr-vk` is paired with `--dynamic-claim --dynamic-vk`, external VK validation also runs strictly in pure Lean (`ClaimPolicy.validateExternalVkBytesPure`, zero Rust FFI).
- **`--outer-vk <vk>` / `--outer-vk-digest <hex>` / `--outer-meta <meta.json>` / `--outer-meta-digest <hex>`:** Verifies `1..=8`-hop `lean-tiling2-v1` `IXSTARK6` v3 outer proofs. Both single-hop `compiled-trace-v1` and the pinned multi-hop `lean-tiling2-v1` ladder (backed by `tools/ep1-tiling2/`) are pinned in `tools/formal-aiur.keys`, so verifying a pinned proof works with zero extra flags. For custom/external `lean-tiling2-v1` chains, `--outer-meta` supplies the JSON metadata (`entrypoint`, `shard_width`, `request_template`, and `hop_pins`) checked live by `OuterCompact.outerClaimOkTiling2Checked` across `1..=8` hops together with `OuterCompact.outerAcceptsStrict`, `OuterCompact.outerKeyChecksPinnedVk`, and `FormalAggregate.validateOuterInputs`; both `--outer-vk-digest` and `--outer-meta-digest` are required without `--dev-keys` whenever `--outer-vk` / `--outer-meta` is a file path (a 64-hex store address self-authenticates).
- **`--backend ixvm-c|ixvm-a` / `--aggr-mode fixed|dynamic` / `--ixvm-compiled*`:** Prove, aggregate, compress, and verify against the default certified `IxCCAiur`-compiled IxVM (`ixvm-c`) or isolated handwritten Aiur IxVM (`--backend ixvm-a`), with either fixed-key (`--aggr-mode fixed`, `MultiStark.FixedIxvmKey`) or dynamic (`--aggr-mode dynamic`, `MultiStark::ix_aggr`) aggregation. Enforces `<path>.pin.json` (`ixcc-aiur-pin/1`) fail-closed (`row_cap ∈ [1, 2^39]`, `certified_build`, `certified_artifact`, `params_entry`, `fuel_erase_min`: `--preset ixvm` defaults to `fuel_erase_min = 2^62 - 1` / `≥ 2^61` at the full Goldilocks `row_cap = 2^39` ceiling — see [security.md](security.md) §3), runs C6-weighted `row_cap` validation on leaf proofs (`batchProofShardRowSum` / `check_proof_row_cap_weighted`), and enforces the fail-closed `2^39` aggregator guard (`FormalAggregate.checkAggregatorRowCapHfuel`). Keep `--dev-keys` out of production and pass `--allow-uncertified-ixvm` only to opt in to uncertified compiled artifacts.
- **`--rust-verifier`:** Rust verifier alone (incompatible with `--ixvm-vk` / `--aggr-vk`).
- **`--dev-keys`:** Accept unpinned development `IXSTARK6` v3 proofs (prints warning, always reports `theorem: none`; not production-secure).

### Policy gates (fail-closed by default)
- **`--require-theorem`:** Refuse any proof whose verification route prints `theorem: none` (for example `--rust-verifier`, `--dev-keys`, `--allow-uncertified-ixvm`, `--allow-custom-binding` without `--binding-proof`, or non-typing claims).
- **`--qrom64`** applies the additional direct-batch gates described in [claims.md](claims.md). It rejects recursive and compact proofs.
- **`ix verify --partition-only --ixe FILE --ixes MANIFEST`** checks the partition and reconstructs claim digests without checking a proof. Verification otherwise requires a proof.
- **`IX_MAX_PROOF_BYTES`** sets a positive input limit in bytes for proof files and stored wrappers. The default is 192 MiB. Wire decoders can enforce smaller limits.
- **`IX_AIUR_CIRCUIT_VERDICT=1`** runs the interpreter with deferred equalities enabled. Ordinary execution skips those checks. Neither execution mode produces a proof.
- **`--binding-proof <proof>`:** Verify a `Binding` proof alongside typing proofs to discharge a custom role table without weakening policy. For non-default role tables, pinned literal-support roles (`Role.pinnedToReference`, e.g. `String.ofList`) are also enforced against the default role table (using `--binding-env`, `--ixe`, or the store) unless `--allow-custom-literal-support` is passed, matching `ixck check`.
- **`--allow-custom-literal-support`:** With `--binding-proof` on a non-default role table, accept custom literal-support bindings (checked by type only, keeping `True` and `True.intro` pinned) and emit a warning.
- **`--binding-env <file.ixe>`:** Run diagnostic off-circuit kernel table admission (does **not** waive `--allow-custom-binding`) and supply role-table bytes for pinned literal-support verification.
- **`--allow-custom-binding`:** Accept a non-default role binding without `--binding-proof`, or a custom literal class.
- **`--allow-axioms` / `--allow-assumptions` / `--allow-assumed-binding`:** Opt into extra axioms, undischarged assumption trees, or assumed bindings.
- **`--allow-eval-claim` / `--allow-contains-claim` / `--allow-reveal-claim` / `--allow-binding-claim`:** Opt into non-typing claim kinds. Shape-18 Mode 2 equality-reflection roots (`EvalDischargedClaim`, validators `14`/`15`) require `--allow-eval-claim` and explicitly report `theorem: none` (distinct from direct typing validators `3`/`4`).
- **`--dynamic-claim <claim> --dynamic-vk <vk> [--allow-dynamic-circuit ...] [--allow-linked-circuit ... --linked-entry ...]`:** Host-validated external VK admission for Shape-17 `DynamicLinkStatement` (`0xE8 0x0D`) and Shape-18 Mode 3a `LinkedClaim` (validators `12`/`13`) claims, with per-shape `theorem:` attribution (`ClaimPolicy.statementDynamicBytes`).

### Opt-in disk caches (off by default)
- `IX_KEY_CHECK_CACHE=1`: Cache validated verifying-key checks on disk.
- `IX_TABLE_ADMISSION_CACHE=1`: Cache diagnostic `--binding-env` kernel table admission results on disk.

### Consumer trust boundary & 5-step self-compile / audit workflow

Human-readable Lean constant names stored in `.ixe` metadata are **unauthenticated display names**: all kernel and STARK proofs bind content-addressed anonymous Ixon hashes, and user-axiom sets (when `--allow-axioms` is used) collapse to the single 32-byte `Ix.AssumptionTree` root digest. To audit a theorem end-to-end without trusting display metadata:

1. `ix compile MyModule.lean --out mymod.ixe` — self-compile the Lean source and resolve the anonymous address with `ix env addr MyModule.myTheorem --ixe mymod.ixe`.
2. `ixck check mymod.ixe` — independently verify the `.ixe` with the standalone certified kernel.
3. `ix prove claim --claim "$(ix claim check "$ADDR")" --ixe mymod.ixe` — prove the committed claim (or use `ix shard split` + `ix prove env --aggregate` for a whole `CheckEnv`).
4. `ix verify <proof>` checks the proof and reports its scope. Add `--require-theorem` to reject routes with open obligations, including default compiled typing and aggregation.
5. `ix check vm --ixe mymod.ixe` / `ix claim check-env` — cross-check environment membership and confirm the verified `CheckEnv` root digest matches your self-compiled `.ixe`. See [claims.md](claims.md) §3 for details.

---

## 5. Legacy Pairing Group: `ix legacy`

All pairing-based BN254 (~100b classical, 0b PQ) and BLS12-381 (~113.4b classical limited by Cheon on Filecoin setup, 0b PQ) commands are academic demonstrations, **not supported in production**, and strictly confined to `ix legacy` (see [legacy-pairing.md](legacy-pairing.md)):

- `ix legacy setup [--bn254 | --bls12-381]` — Download/verify KZG powers-of-tau SRS files.
- `ix legacy aiur-key` / `ix legacy aiur-check` / `ix legacy aiur-chain-key` — Manage legacy Aiur `CompressGL` / GL-to-BN keys (uses `*-digest` pins).
- `ix legacy run-stages` — Execute single-process Aiur L3 compression stage manifests.
- `ix legacy compress` — Legacy pairing compression (`--backend ixvm-a` + `--aiur-stages`/`--aiur-gl`/`--aiur-chain`, `--dev-srs`).
- `ix legacy verify` — Legacy pairing verification (`--backend ixvm-a` + `--l3-verifier`/`--aiur-gl`/`--aiur-chain`, `*-digest` pins, `--dev-srs`).

---

## 6. Developer & Diagnostics Group: `ix dev`

Developer, diagnostic, benchmarking, and P2P commands live exclusively under `ix dev`:

- `ix dev bench <run|compare|report|bmf|fetch-main|plots|ci>` — Benchmark runner and reporting (supports `--env-mode compress` with `stark` / `stark-zk` Endpoint 1 modes and `--ixvm-backend ixvm-c|ixvm-a`).
- `ix dev codegen [--check | -o <dir>]` — Regenerate or verify formal generated code and `KernelRoleSpec.lean`.
- `ix dev validate-lean <file.lean | --ixe <file>>` — Validate Lean-side compilation, serde, projection/reader fidelity, and decompilation invariants.
- `ix dev diff <old.ixe> <new.ixe>` — Structured root-caused diff of two `.ixe` environments (`-v/--verbose`, `--meta`, `--json`).
- `ix dev decompile <file.ixe>` — Decompile an `.ixe` environment back to Lean constants (`--json`, `--bench-out`/`--bench-name`).
- `ix dev compile-export <file.ndjson>` — Compile `lean4export` NDJSON exports (cross-toolchain fixtures).
- `ix dev net <serve|put|get>` — Peer-to-peer content-addressed artifact transfer over `iroh` (binary-safe `put`/`get`, `-o/--out`).

---

## 7. Certified x86-64 Compiler: `ixcc`

`ixcc` (`lake -d IxCC exe ixcc`, `0` native externs) compiles Ixon closures to certified static Linux x86-64 ELFs:

| Command | Summary |
|---|---|
| `ixcc compile <closure.ixe> [--equations eq.json] --root <target> [flags]` | Compile with fail-closed certificate replay (`--rc auto\|on\|off`, `--opt`, `--bignat`, `--exe <out> [--embed-cert] [--machine\|--stdin]`, `--emit-cert <file>`). |
| `ixcc check-cert <closure.ixe> [--equations eq.json] --root <target> --cert <file> [--stdin]` | Independently recheck an emitted compilation certificate (including `--stdin` `ByteArray` executable targets). |
| `ixcc verify-exe <elf-bin> [--expect-target <addr>] [--expect-env <addr>]` | Verify an embedded certificate inside a standalone `--exe --embed-cert` ELF binary. |

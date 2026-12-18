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
- **Exit codes:** `0` ok, `1` runtime/verification failure, `2` CLI usage error, `4` partial compile output (`ix compile --allow-partial`), `6` unauthenticated margin inclusion check (`ix margin verify --root`/`--table` without `--proof`) — plus `ixck`'s documented kernel exit codes `3`/`4`/`5`/`6`/`8`/`9`. All errors and warnings go to `stderr`.

---

## 1. Standalone Kernel Checker: `ixck`

`ixck` links only the certified kernel and minimal CPU support (no prover, no networking, no CUDA).

| Command | Summary |
|---|---|
| `ixck check <file.ixe> [flags]` | Complete bound runs use certified logical or tiered admission. Persist an `IXHC` receipt with `--host-out` or `--host-store`, and `--host-v2` to bind the checker executable, policy and main partition. Selected (`--consts`/`--consts-file`), capped (`--max`), and `--allow-declined` checks give uncertified per-record verdicts. Supports `--json` (stdout summary) and `--bench-out`/`--bench-name`. Exit codes: `0` whole-artifact accepted, `2` usage, `3` kernel reject, `4` partial/selected/uncertified (selected, capped, `--allow-declined`, or whole run without binding), `5` conditional on user axioms, `6` resource limit declined, `8` unsupported declarations without rejects, `9` tier axiom or tier main. See [kernel exit codes](../IxCK/Kernel.lean). |
| `ixck verify-host <addr> <file.ixe> [--statement-file <file.ixhc>]` | Authenticate and replay an `IXHC` receipt under the current specification and local pin policy. Defaults to v1; pass [`--v2`](../Ix/HostAdmission.lean) for v2 under the same executable and resolved limits. Published names are outside replay. |

---

## 2. Core `ix` Commands (15 Top-Level Commands)

### Core workflow (7)

| Command | Summary |
|---|---|
| `ix compile <file.lean> [flags]` | Compile a Lean source file into a canonical, role-bound Ixon `.ixe` artifact using the certified compiler (`Ix.Cert.compileReport`). The argument is a path inside a Lake project, not a module name; `lake build` runs first unless `--no-build` is passed. Selectors: `--local`, `--consts`, `--consts-file`, `--module` (without one the whole import environment is compiled). Also supports `--anon`, `--equations`/`--no-equations`, `--allow-partial` (writes the grounded subset despite requested compilation failures and exits `4`, emitting JSON `ok=false, partial=true`), `--report`, `--json`, `--bench-out`/`--bench-name`, `-o/--out`. |
| `ix elab <source.ix> [flags]` | Run the native Ix frontend. Emit `Ixon.ElabClaim` (`0xE8 0x0B`) with `--claim-out`, an environment with `-o/--out`, syntax with `--stx-out`, or a JSON summary with `--json`. `--lite` selects E12-lite. `--verify-claim` repeats the native computation and checks commitments only (no typing judgment, no certified frontend circuits). `norm_num`, `ring` and `omega` close a goal only with a proof term; `--decide-oracle` (off by default, unsound) lets them use `_Ix.decideCert : ∀ (p : Prop), p` instead (emits no claim; `ixck check` declines it). The default prelude is not Lean's `Init` (seeds `Char` and 19 primitives as axioms) and `ix elab` attaches no role binding, so `ixck check` does not accept an environment elaborated over it ([quickstart](quickstart.md), section 1). |
| `ix check kernel <file.ixe> [flags]` | Identical alias for `ixck check <file.ixe>` inside `ix`. |
| `ix check vm [flags] [const...]` | Execute claims in the formal Aiur IxVM without proving (`--backend ixvm-c\|ixvm-a`, `--ixe`, `--ixes`, `--claim`, `--jobs`, `--ram-budget`, `--report`, `--bench-out`/`--bench-name`). No proof is produced or verified, and circuit-only assertions are skipped unless `IX_AIUR_CIRCUIT_VERDICT=1`. |
| `ix prove claim [flags] [const...]` | Prove one or more individual claims (`--claim <digest>`, `--ixe <file>`, `--backend ixvm-c\|ixvm-a`, `--gpu-device`, `--max-ram`). |
| `ix prove env <file.ixe> [flags]` | Prove a sharded environment (`--ixes <manifest>`, `--aggregate`, `--out-ixes`, `--assume-binding`, `--binding-proof`, `--lanes`, `--jobs`, `--max-ram`, `--gpu-device`, `--compress` with `--mode stark\|stark-zk` (`stark-zk` is in progress, no privacy claim; see `ix compress`), `--profile compact\|balanced\|fast`, `--hops N`). |
| `ix prove binding <file.ixe> [flags]` | Prove a `Binding` claim asserting that an environment's role table satisfies this build's `Ix.SpecDigest` (`-o/--out`, `--json`, `--backend ixvm-c\|ixvm-a`, `--max-ram`). |
| `ix aggregate [flags] [proof...]` | Fold proved shards or subtrees into a single root proof (`--ixe`, `--ixes`, `--ixc <catalog-dir>`, `--binding-proof`, `--aggr-mode fixed\|dynamic`, `--plan-only`, `--subtree`, `--structural-above`, `--wrap-root`). |
| `ix compress [flags] <root-proof>` | Shrink an aggregate `CheckEnv` or `Catalog` root into a compact Endpoint 1 STARK (`IXSTARK6` v3, zero trusted setup). Flags: `--mode stark\|stark-zk` (default `stark`, transparent; `stark-zk` is Protocol `v6-zk`, **in progress** in 0.5 — not certified end to end, no privacy/hiding claim; only 123.7-bit single-verifier classical byte-ROM soundness is proved, assuming offline fixed-root facts on 4-hop pinned keys, and `ix verify` prints an in-progress warning on acceptance), `--profile compact\|balanced\|fast` (default `compact`: `ULTRA_COMPACT_400KB_ZK` `lb=4, q=55, qpow=30` for 1-hop / `ULTRA_COMPACT_400KB_ZK_LB5` `lb=5, q=44, qpow=30` for multi-hop; `balanced`: `q=58/45, qpow=28`; `fast`: `q=62/47, qpow=24`), `--hops <N>` (default `1`, ~5 MiB `compiled-trace-v1`; pass `--hops 4` or `--tiling2-bundle <dir>` for the pinned 4-hop `lean-tiling2-v1` ladder under 500 KiB — the prover bundle is not shipped, `tools/ep1-tiling2/` holds only outer keys/metadata, and `Scripts/BuildEp1Tiling2Bundle.sh` builds one), `--spill-dir <dir>`, `--gpu-device N`, `--json`. Unpinned development keys (`--dev-keys`) and `--allow-uncertified-ixvm` live under `ix dev compress`. |
| `ix verify [flags] <proof...>` | Verify direct, aggregate, catalog, dynamic-link, or shrunk `IXSTARK6` v3 STARK proofs under fail-closed claim policy (see §4). Accepts zero legacy pairing flags and zero dev-only check-skipping flags (`--dev-keys`, `--allow-uncertified-ixvm`, `--rust-verifier`, `--record` live under `ix dev verify`). |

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
| `ix dev <subcommand>` | Developer, diagnostic, benchmarking, and P2P tools (see §6): `bench`, `codegen`, `validate-lean`, `diff`, `decompile`, `compile-export`, `net {serve, put, get}`, plus dev-flag variants of `check`, `prove`, `aggregate`, `compress`, `verify`, `shard`, and `margin`. |
| `ix legacy <subcommand>` | Legacy BN254/BLS12-381 KZG/PLONK pairing demonstrations — **not supported in production** (see §5): `setup`, `aiur-key`, `aiur-check`, `aiur-chain-key`, `run-stages`, `compress`, `verify`. |

---

## 3. Amortized Margin Proofs: `ix margin`

`ix margin` operates on sorted canonical Merkle trees. With `--proof`, the table's root must equal the root of the `CheckEnv` claim, so the table has to be the whole claimable set of the proven environment (at most 256 constants); a curated subset of a larger environment cannot be bound to its proof in 0.5 and is checked against a root supplied with `--root` instead:

| Subcommand | Wire format & budget | Key flags |
|---|---|---|
| `ix margin export` | Canonical JSON table of ≤ 256 constants (depth ≤ 8); optionally persists `Ix.AssumptionTree` into the store. With `--proof`, cryptographically verifies the backing `CheckEnv` proof (and its claim policy) before checking root equality and stamping the table | `--ixe <file>` + `--consts` / `--consts-file` (or `--leaves <hex,...>`), `--max <1..256>`, `--root <hex>`, `--proof <agg-proof>`, `-o/--out <file.json>`, `--no-store`, `--json` |
| `ix margin prove <target>` | Path-only: `[index:1B][siblings:depth×32B]` = **257 B** for 256 constants (`≤ 262 B`). With `--embed-leaf` (≤ 128 constants, depth ≤ 7): `[index:1B][leaf:32B][siblings:depth×32B]` = **257 B** (`≤ 262 B`). | `--table <file.json>` (or `--ixe`/`--leaves`), `--embed-leaf`, `-o/--out <file.ixmp>`, `--json` |
| `ix margin verify <proof>` | Decodes raw binary file or hex string and checks canonical Merkle inclusion. Exits `0` when backed by a verified `--proof`; `--root` or `--table` alone (without `--proof`) is unauthenticated and exits `6` | `--root <hex>` / `--proof <agg-proof>` / `--table <file.json>`, `--leaf <hex>` or `--const <name>` (`--ixe` or `--table`), `--embed-leaf`, `--json` |

---

## 4. `ix verify` Safety Gates and Verification Modes

### Verifier backend selection
- **Default:** Dual agreement of the Lean verifier (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`), pure-Lean production verifier (`Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction`), and Rust verifier against keys pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys). For shrunk `IXSTARK6` v3 outer proofs, `ix verify` runs CertiFRI's strict compact Lean verifier `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict` (`rejectInactivePreprocessed := true`, discharging Option B `MixedCompact` fixed-activity checks live) alongside the Rust shrinker verifier.
- **`--ixvm-vk <vk>` / `--aggr-vk <vk>`:** Pure-Lean production path — loads no `.ixa` artifact and invokes **no Rust verifier** for batch verification (key must match `tools/formal-aiur.keys`). When `--aggr-vk` is paired with `--dynamic-claim --dynamic-vk`, external VK validation also runs strictly in pure Lean (`ClaimPolicy.validateExternalVkBytesPure`, zero Rust FFI).
- **`--outer-vk <vk>` / `--outer-vk-digest <hex>` / `--outer-meta <meta.json>` / `--outer-meta-digest <hex>`:** Both single-hop `compiled-trace-v1` and a 4-hop `lean-tiling2-v1` ladder (outer keys and metadata in `tools/ep1-tiling2/`, `"hops": 4`) are pinned in `tools/formal-aiur.keys`, so a proof made with the pinned ladder needs none of these flags. The envelope format admits `lean-tiling2-v1` chains of up to 8 hops. For custom/external `lean-tiling2-v1` chains, `--outer-meta` supplies the JSON metadata (`entrypoint`, `shard_width`, `request_template`, and `hop_pins`) checked live by `OuterCompact.outerClaimOkTiling2Checked` together with `OuterCompact.outerAcceptsStrict`, `OuterCompact.outerKeyChecksPinnedVk`, and `FormalAggregate.validateOuterInputs` (cross-checking Rust-returned `zk`, pinned `key`, and `fixed` emptiness); both `--outer-vk-digest` and `--outer-meta-digest` are required without `ix dev verify --dev-keys` whenever `--outer-vk` / `--outer-meta` is a file path (a 64-hex store address self-authenticates). `lean-wide-v1` outer envelopes (including 1-hop) and 2-hop wide outer envelopes are refused without `ix dev verify --dev-keys`.
- **`--backend ixvm-c|ixvm-a` / `--aggr-mode fixed|dynamic` / `--ixvm-compiled*`:** Prove, aggregate, compress, and verify against the default certified `IxCCAiur`-compiled IxVM (`ixvm-c`) or isolated handwritten Aiur IxVM (`--backend ixvm-a`), with either fixed-key (`--aggr-mode fixed`, `MultiStark.FixedIxvmKey`) or dynamic (`--aggr-mode dynamic`, `MultiStark::ix_aggr`) aggregation, as well as the pure-Lean zero-FFI `--ixvm-vk` + `--aggr-vk` path. Enforces `<path>.pin.json` (`ixcc-aiur-pin/1`) fail-closed (`row_cap ∈ [1, 2^39]`, `certified_build`, `certified_artifact`, `params_entry`, `fuel_erase_min`: `--preset ixvm` defaults to `fuel_erase_min = 2^61` at the full Goldilocks `row_cap = 2^39` ceiling — see [security.md](security.md) §3), runs C6-weighted `row_cap` validation on leaf proofs (`batchProofShardRowSum` / `check_proof_row_cap_weighted`), and enforces the fail-closed `2^39` aggregator guard (`FormalAggregate.checkAggregatorRowCapHfuel`). The repository pins the compiled artifact, verifying key, entry and pin-file digest in `tools/formal-aiur.keys` under `ixvm-c` and `ixvm-c-pin`. `--dev-keys` and `--allow-uncertified-ixvm` are not exposed on release commands; use the matching `ix dev <subcommand>` variant (see §6).
- **`ix dev verify --rust-verifier`:** **Diagnostic-only** Rust verifier alone (not exposed on release `ix verify`; incompatible with `--ixvm-vk` / `--aggr-vk` and `--qrom64`). Bypasses the Lean batch verifier, pure-Lean production verifier, `consumerKeyCheck`, `outerAcceptsStrict`, Lean outer claim/key checks (`outerKeyChecksPinnedVk`), and zk outer-VK `admitted_budget` checks; emits a diagnostic warning and reports `theorem: none`. Do not use for production verification.
- **`ix dev verify --dev-keys`:** Accept unpinned development `IXSTARK6` v3 proofs (not exposed on release `ix verify`; prints warning, always reports `theorem: none`; not production-secure).

### Policy gates (fail-closed by default)
- **`--require-theorem`:** Refuse any proof whose verification route prints `theorem: none`. In 0.5 that includes the default routes: direct compiled IxVM-C typing, aggregates and compact proofs all print `theorem: none`, as do `ix dev verify`'s `--rust-verifier`, `--dev-keys`, and `--allow-uncertified-ixvm`, `--allow-custom-binding` without `--binding-proof`, and non-typing claims. The line therefore does not by itself separate a production route from a development one.
- **`--qrom64`** applies the additional direct-batch gates described in [claims.md](claims.md) and [security.md](security.md) (64.0-bit typed ideal-sponge standard QRO, single outermost verifier call only, direct IxVM-C `≤ 4,096` shards and `≤ 2^23` height with fixed columns bound; not byte-level BLAKE3). It rejects recursive and compact proofs.
- **`--aggregate` without `--ixe`:** Refused by default. Pass `--ixe FILE [--ixes MANIFEST]` to bind the root to a local environment and report covered/excluded constants, or pass **`--root-only`** to verify only against the proof's own bundled claim (prints a warning to `stderr`; leaf closure is not checked against a local environment).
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

### Disk caches (disabled)
- `IX_KEY_CHECK_CACHE` and `IX_TABLE_ADMISSION_CACHE` are **unconditionally disabled**: setting either prints a warning to `stderr` and is ignored so key checks and diagnostic `--binding-env` kernel table admission always run.

### Consumer trust boundary & 5-step self-compile / audit workflow

Human-readable Lean constant names stored in `.ixe` metadata are **unauthenticated display names**: all kernel and STARK proofs bind content-addressed anonymous Ixon hashes, and user-axiom sets (when `--allow-axioms` is used) collapse to the single 32-byte `Ix.AssumptionTree` root digest. To audit a theorem end-to-end without trusting display metadata:

1. `ix compile MyModule.lean --out mymod.ixe` — self-compile the Lean source and resolve the anonymous address with `ix env addr MyModule.myTheorem --ixe mymod.ixe`.
2. `ixck check mymod.ixe` — independently verify the `.ixe` with the standalone certified kernel.
3. `ix prove claim --claim "$(ix claim check "$ADDR")" --ixe mymod.ixe` — prove the committed claim (or use `ix shard split` + `ix prove env --aggregate` for a whole `CheckEnv`).
4. `ix verify <proof>` checks the proof and reports its scope. Add `--require-theorem` to reject routes with open obligations, including default compiled typing and aggregation.
5. For a `CheckEnv` aggregate or compressed `IXSTARK6` proof, bind the proof to your self-compiled environment and shard manifest via `ix verify --aggregate --ixe mymod.ixe --ixes mymod.ixes <proof>` (multi-shard aggregates use structural roots determined by the manifest, so comparing against a plain `ix claim check-env` root will not match; `ix verify` reports exact covered vs. excluded counts—unsafe, partial, `sorryAx`, `Lean.ofReduceBool`, and `trustCompiler` constants are excluded from the claimable set). `ix check vm --ixe mymod.ixe` re-executes IxVM on the constants; it verifies no proof. See [claims.md](claims.md) §3 for details.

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
- `ix dev codegen [--check] [-o <dir>]` — Regenerate or check generated role-spec outputs; `--check` compares only `Tests/Fixtures/role-binding-v2/spec-shape.tsv` and `IxVM_A/IxVM_A/Source/KernelRoleSpec.lean`.
- `ix dev validate-lean <file.lean | --ixe <file>>` — Validate Lean-side compilation, serde, projection/reader fidelity, and decompilation invariants.
- `ix dev diff <old.ixe> <new.ixe>` — Structured root-caused diff of two `.ixe` environments (`-v/--verbose`, `--meta`, `--json`).
- `ix dev decompile <file.ixe>` — Decompile an `.ixe` environment back to Lean constants (`--json`, `--bench-out`/`--bench-name`).
- `ix dev compile-export <file.ndjson>` — Compile `lean4export` NDJSON exports (cross-toolchain fixtures).
- `ix dev net <serve|put|get>` — Peer-to-peer content-addressed artifact transfer over `iroh` (binary-safe `put`/`get`, `-o/--out`). A demonstration: the server has no per-peer quota and no tests.
- `ix dev <check vm | prove {claim,env,binding,elab} | aggregate | compress | verify | shard refine | margin {export,verify}>` — Non-production variants running the same handlers as the release commands while adding `--dev-keys` and `--allow-uncertified-ixvm` (plus `--rust-verifier` on `verify` and `margin {export,verify}`, and `--record` on `verify`). `ix dev verify --dev-keys` is also required to verify `lean-wide-v1` (including 1-hop) and 2-hop wide outer `IXSTARK6` proofs.

---

## 7. Certified x86-64 Compiler: `ixcc`

`ixcc` (`lake -d IxCC exe ixcc`, `0` native externs) compiles Ixon closures to certified static Linux x86-64 ELFs:

| Command | Summary |
|---|---|
| `ixcc compile <closure.ixe> [--equations eq.json] --root <target> [flags]` | Compile with fail-closed certificate replay (`--rc auto\|on\|off`, `--opt`/`--no-opt`, `--isa base\|modern\|avx512`, `--nat-cells`, `--exe <out> [--embed-cert] [--machine\|--stdin]`, `--emit-cert <file>`). The default certification level is grounded (`--grounded`); `--opt`, `--stdin`, `--nat-cells`, and `--isa base\|modern` are grounded end-to-end; `--machine` needs `--shape-only`. The command prints the level it reached. |
| `ixcc check-cert <closure.ixe> [--equations eq.json] --root <target> --cert <file> [--stdin]` | Independently recheck an emitted compilation certificate (including `--stdin` `ByteArray` executable targets). |
| `ixcc verify-exe <elf-bin> [--expect-target <addr>] [--expect-env <addr>]` | Verify an embedded certificate inside a standalone `--exe --embed-cert` ELF binary. |

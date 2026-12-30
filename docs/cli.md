# CLI Reference (Ix 0.6.0)

Ix 0.6.0 ("Bourbaki", Lean `v4.37.1`, `IxVersion = [0x00, 0x06]`, Pure Protocol `v7` STARKs: $\mathbb{F}_{p^5}$ + `BLAKE2b-512` 128-bit PQ QROM `CDHZ25`, `lb=3, mla=4, lfp=8, q=187, qpow=28` contractive recursion + `FixedIxvmKeyV7` + bound Option D2 `CertiWHIR` `F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` `m=23` ZK; `64 B` `B2M16` content addressing; legacy Protocol `v6`, unbound `v1` WHIR stubs, and BN254 retired fail-closed) exposes three user executables (plus `ix-prover` and `stark-export` for GPU E2E Pure `v7` / `CertiWHIR` workflows):
- **`ix`** — compiler, `.ix` frontend, kernel/VM checker, Pure `v7` prover, 21-shape (`0..20`) aggregator, verifier, and environment/margin/catalog tooling.
- **`ixck`** — standalone certified kernel checker (`0` prover/CUDA linkage).
- **`ixcc`** — certified x86-64 native ELF compiler (`IxCC/`, `0` native externs, Mode `0x03`/`0x04` & `thread-exe`).

### Global conventions (`ix`)
- **Store directory:** `--store <dir>` (global flag accepted before or after subcommands; also via `IX_STORE_DIR`) overrides `~/.ix/store`.
- **Output paths & verbosity:** `-o, --out <path>` for output artifacts, `-v, --verbose` for verbose logs.
- **Machine-readable output:** `--json` prints structured JSON to **stdout** on commands that support it (note: `ix verify` emits structured prose rather than `--json`); benchmark row file output uses `--bench-out <path>` + `--bench-name <name>`.
- **Backend & aggregation selection:** `--backend ixvm-c|ixvm-a` (default `ixvm-c`, compiled from Ixon); `--aggr-mode fixed|dynamic` (default `fixed` on `ixvm-c` when `aggregation-v7-c` is pinned and on `ixvm-a` when `aggregation-v7-a` is pinned; `IX_AGGR_FIXED_IXVM_VK` is not read). Legacy Protocol `v6` (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, `Fp^3` BLAKE3, `mla=1`) envelopes and keys are rejected fail-closed across `ix verify`, `ix compress`, `ix aggregate`, and `ix prove`.
- **Exit codes:** `0` ok (complete certified check), `1` runtime/verification failure, `2` CLI usage error, `4` partial / uncertified check (`ixck --consts/--consts-file/--max/--allow-declined`, `ix compile --allow-partial` with ungrounded constants, `ix check vm` without `IX_AIUR_CIRCUIT_VERDICT=1`, `ix legacy setup --dev-srs`, `ix legacy verify --dev-srs`), `6` unauthenticated margin root (`ix margin verify` without `--proof`) or kernel resource limit declined, plus `ixck`'s `3` (rejected), `5` (conditional on user axioms), `8` (unsupported declarations), `9` (tier axiom/main). All errors and warnings go to `stderr`.

---

## 1. Standalone Kernel Checker: `ixck`

`ixck` links only the certified kernel and minimal CPU support (no prover, no networking, no CUDA).

| Command | Summary |
|---|---|
| `ixck check <file.ixe> [flags]` | Complete bound runs use certified logical or tiered admission (`CheckLeanCmd.runExit_zero` proves exit `0` implies complete, unconditional logical whole-artifact admission). Persist an `IXHC` v2 receipt (binding checker executable, reference table, pin policy, limits, and main partition) by default with `--host-out` or `--host-store`; pass `--host-v1` for legacy v1 receipts. Selected (`--consts`/`--consts-file`), capped (`--max`), unbound, and `--allow-declined` checks give uncertified per-record verdicts and exit `4` (`partial`). Supports `--json` (stdout summary) and `--bench-out`/`--bench-name`. Exit codes: `0` accepted, `2` usage, `3` kernel reject, `4` partial/uncertified check, `5` conditional on user axioms, `6` resource limit declined, `8` unsupported declarations without rejects, `9` tier axiom or tier main. See [kernel exit codes](../IxCK/Kernel.lean). |
| `ixck verify-host <addr> <file.ixe> [--statement-file <file.ixhc>]` | Authenticate and replay an `IXHC` receipt under the current specification and local pin policy. Defaults to [`IXHC` v2](../Ix/HostAdmission.lean) (binding executable digest, reference table, pin policy, limits, and main partition); pass `--v1` to opt into legacy v1 replay. Published names are outside replay. |

---

## 2. Core `ix` Commands (15 Top-Level Commands)

### Core workflow (7)

| Command | Summary |
|---|---|
| `ix compile <file.lean> [flags]` | Compile a Lean source file into a canonical, role-bound Ixon `.ixe` artifact using the certified compiler (`Ix.Cert.compileReport`). The argument is a path inside a Lake project, not a module name; `lake build` runs first unless `--no-build` is passed. Selectors: `--local`, `--consts`, `--consts-file`, `--module` (without one the whole import environment is compiled). `--allow-partial` serializes the grounded subset when ungrounded constants are dropped, emits `PARTIAL:` to `stderr`, writes `"ok": false, "partial": true` in `--json` (`"partial"` in `--bench-out`), and exits `4`. Also supports `--anon`, `--equations`/`--no-equations`, `--report`, `--json`, `--bench-out`/`--bench-name`, `-o/--out`. |
| `ix elab <source.ix> [flags]` | Run the native Ix frontend. Emit `Ixon.ElabClaim` (`0xE8 0x0B`) with `--claim-out`, an environment with `-o/--out`, syntax with `--stx-out`, or a JSON summary with `--json`. `--lite` selects E12-lite. `--verify-claim` repeats the native computation and prints `commitments-match` (commitments only; no kernel typing or STARK proof). `norm_num`, `ring` and `omega` close a goal only with a proof term; `--decide-oracle` (off by default, unsound) lets them use `_Ix.decideCert : ∀ (p : Prop), p` instead (emits no claim; `ixck check` declines it). The default prelude is not Lean's `Init` (seeds `Char` and 19 primitives as axioms) and `ix elab` attaches no role binding, so `ixck check` does not accept an environment elaborated over it ([quickstart](quickstart.md), section 1). |
| `ix check kernel <file.ixe> [flags]` | Identical alias for `ixck check <file.ixe>` inside `ix`. |
| `ix check vm [flags] [const...]` | Execute claims in the formal Aiur IxVM without proving (`--backend ixvm-c\|ixvm-a`, `--ixe`, `--ixes`, `--claim`, `--jobs`, `--ram-budget`, `--report`, `--bench-out`/`--bench-name`). No STARK proof is verified; execution mode exits `4` (`partial`) unless `IX_AIUR_CIRCUIT_VERDICT=1` enforces deferred circuit assertions. |
| `ix prove claim [flags] [const...]` | Prove one or more individual claims (`--claim <digest>`, `--ixe <file>`, `--backend ixvm-c\|ixvm-a`, `--gpu-device`, `--max-ram`). Bypass flags (`--dev-keys`, `--allow-uncertified-ixvm`) live under `ix dev prove claim`. |
| `ix prove env <file.ixe> [flags]` | Prove a sharded environment (`--ixes <manifest>`, `--aggregate`, `--out-ixes`, `--assume-binding`, `--binding-proof`, `--lanes`, `--jobs`, `--max-ram`, `--gpu-device`, `--compress` with `--mode stark\|stark-zk`, `--profile compact\|balanced\|fast`, `--hops N`). Self-checks run under `BatchVerifier.Mode.lean` (Lean + Rust). Bypass flags live under `ix dev prove env`. |
| `ix prove binding <file.ixe> [flags]` | Prove a `Binding` claim asserting that an environment's role table satisfies this build's `Ix.SpecDigest` (`-o/--out`, `--json`, `--backend ixvm-c\|ixvm-a`, `--max-ram`). Bypass flags live under `ix dev prove binding`. |
| `ix aggregate [flags] [proof...]` | Fold proved shards or subtrees into a single root proof (`--ixe`, `--ixes`, `--ixc <catalog-dir>`, `--binding-proof`, `--aggr-mode fixed\|dynamic`, `--plan-only`, `--subtree`, `--structural-above`, `--wrap-root`). Self-checks run under `BatchVerifier.Mode.lean` (Lean + Rust). Bypass flags live under `ix dev aggregate`. |
| `ix compress [flags] <root-proof>` | Compress a verified Pure Protocol `v7` aggregate root (`CheckEnv` or `Catalog`, `IXV7AG0\0` / `F9 00 00 06`) into a cryptographically bound Option D2 `CertiWHIR` `v2` (`WHIR-in-WHIR`, `WhirEnvelopeHeaderV2`) proof: `--mode stark` emits `F9 04 00 06` Transparent (`< 512,000 B` / `< 500 KiB`), and `--mode stark-zk` emits `F9 05 00 06` ZOOK MSB ZK (`< 560,000 B` / `< 550 KiB`, Option D2 `m=23`, `~526–530 KiB`, `64 B` leaf salts). Cryptographically verifies the input Pure `v7` proof in both Lean and Rust, enforces pinned Option 1A `DOM_V7_VK_AUTH` digests in `tools/formal-aiur.keys`, proves `Hop 3` (`PROG_VERIFY_BATCH_V7`) + `Hop 4` (`WhirVerAir`), and self-verifies before writing. Legacy Protocol `v6` (`IXSTARK6\0` / `IXAGGR2\0` / `F8 00 00 06`) and unbound `v1` WHIR stubs are retired fail-closed. |
| `ix verify [flags] <proof...>` | Verify fully-bound Pure `v7` STARK proofs — direct (`IXV7VM0\0` / `IXV7LF0\0` / `F9 00 00 06` / `F9 02 00 06`), aggregate (`IXV7AG0\0` / `F9 00 00 06` / `F9 02 00 06`; requires `--ixe` unless `--root-only`), catalog (`--aggregate --ixc`), and **bound Option D2 `CertiWHIR` `v2` envelopes** (`F9 04 00 06` `< 512,000 B` Trans / `F9 05 00 06` `< 560,000 B` `m=23` ZK, verified purely in Lean with zero FFI via `Ix.Cert.Whir.BoundVerifier` against compiled `WhirVerTables` and pinned `DOM_V7_VK_AUTH` digests) — under fail-closed claim policy (`BatchVerifier.Mode.lean`, see §4). Rejects all retired Protocol `v6` envelopes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`), legacy unbound `v1` (`envelopeVersion = 1`) WHIR PCS stubs (`rc=1`), retired BN254 (`IXL3BN1\0`), bypass flags, prover-chosen-key flags, and legacy pairing flags fail-closed. Legacy `v1` PCS-only diagnostics require `ix dev verify --diagnostic-pcs-only`; Pure-`v7` `F9 00` envelopes can also be independently verified zero-FFI in pure Lean via `stark-export verify-v7 --tamper-test`. |

### Resource namespaces (6)

| Command | Summary |
|---|---|
| `ix env <pack\|merge\|addr\|name>` | Environment & store utilities: `pack` (single-root store bundle or `--consts`/`--consts-file` extraction), `merge` (`-o/--out` union of `.ixe` / `--ixc`), `addr` (constant name → 128-hex `64 B` `B2M16` address), `name` (address → Lean name). All support `--json`. |
| `ix shard <split\|refine\|graph\|claims>` | Partitioning & manifest workflows: `split` (partition `.ixe` for host RAM/GPU budgets or `--shards N`), `refine` (split heavy shards in-process), `graph` (dependency DOT/JSON), `claims` (inspect shard claims). |
| `ix claim <check\|check-env\|contains\|reveal\|eval\|catalog\|binding>` | Build and persist canonical `Ix.Claim` records in the store and print their 128-hex `64 B` `B2M16` digest (all 7 subcommands support `--json`). |
| `ix tree <canonical\|env>` | Build and persist canonical Merkle trees (`Ix.AssumptionTree`) in the store (`--json`). |
| `ix margin <export\|prove\|verify>` | Curate ≤ 256-constant canonical export tables and generate/verify **513-byte** (`≤ 524 B` wire budget) `B2M16` Merkle inclusion proofs (see §3). |
| `ix catalog <assemble\|verify\|info>` | Assemble (`-o/--out`), structurally verify (`verify` checks manifest/piece hashes only — prints `structure-ok`, no STARK proof verified), and inspect multi-toolchain `.ixc` proof catalogs (`--json`). |

### Scoped non-production groups (2)

| Command | Summary |
|---|---|
| `ix dev <subcommand>` | Non-release bypass verifiers/producers, diagnostics, benchmarking, and P2P tools (see §6): `verify`, `prove {claim,env,binding,elab}`, `compress`, `aggregate`, `check-vm`, `margin {export,verify}`, `bench`, `codegen`, `validate-lean`, `diff`, `decompile`, `compile-export`, `net {serve, put, get}`. |
| `ix legacy <subcommand>` | Legacy BLS12-381 KZG/PLONK pairing demonstration (BN254/EP3 removed in Ix 0.6.0) — **not supported in production** (see §5): `setup`, `aiur-key`, `aiur-check`, `aiur-chain-key`, `run-stages`, `compress`, `verify`. |

---

## 3. Amortized Margin Proofs: `ix margin`

`ix margin` operates on sorted canonical `B2M16` (`64 B` `BLAKE2b-512`) Merkle trees. With `--proof`, the table's root must equal the root of the `CheckEnv` claim, so the table has to be the whole claimable set of the proven environment (at most 256 constants); a curated subset of a larger environment cannot be bound to its proof in 0.6.0 and is checked against a root supplied with `--root` instead:

| Subcommand | Wire format & budget | Key flags |
|---|---|---|
| `ix margin export` | Canonical JSON table of ≤ 256 constants (depth ≤ 8); cryptographically verifies `--proof` before binding it into the table JSON | `--ixe <file>` + `--consts` / `--consts-file` (or `--leaves <128-hex,...>`), `--max <1..256>`, `--root <128-hex>`, `--proof <agg-proof>`, `--backend`, `--aggr-mode`, `-o/--out <file.json>`, `--no-store`, `--json` |
| `ix margin prove <target>` | Path-only: `[index:1B][siblings:depth×64B]` = **513 B** for 256 constants (`≤ 524 B` wire budget). With `--embed-leaf` (≤ 128 constants, depth ≤ 7): `[index:1B][leaf:64B][siblings:depth×64B]` = **513 B** (`≤ 524 B` wire budget). | `--table <file.json>` (or `--ixe`/`--leaves`), `--embed-leaf`, `-o/--out <file.ixmp>`, `--json` |
| `ix margin verify <proof>` | Decodes raw binary file or hex string and checks canonical `B2M16` Merkle inclusion. Exits `0` only when `--proof` cryptographically verifies the backing `CheckEnv` proof; checking an unauthenticated `--root` or `--table` without `--proof` prints `inclusion-only (UNAUTHENTICATED ROOT)` and exits `6`. | `--root <128-hex>` / `--proof <agg-proof>` / `--table <file.json>`, `--leaf <128-hex>` or `--const <name>` (`--ixe` or `--table`), `--ixes`, `--backend`, `--aggr-mode`, `--structural-above`, `--embed-leaf`, `--json` |

---

## 4. `ix verify` Safety Gates and Verification Modes

### Verifier backend selection
- **Default (`BatchVerifier.Mode.lean` everywhere — Pure Protocol `v7`):** Verifies Pure Protocol `v7` (`F9 00 00 06`, `IXV7VM0\0`, `IXV7AG0\0`, `Fp^5` + `BLAKE2b-512` 128-bit PQ QROM, `lb=3, mla=4, lfp=8, q=187, qpow=28`) proofs against the rotated keys pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys) (`ixvm-a`, `ixvm-c`, `ixvm-c-pin`, `aggregation-v7`, `aggregation-v7-a`, `aggregation-v7-c`, with `vk-b2m16`, `*-vk64`, and `*-zk-vk64` 64-byte digests), plus in-process `checkFixed` and `Ix.Cert.V7.Params` policy enforcement. Producer self-checks (`ix aggregate`, `ix prove env --aggregate`, `ix aggregate --ixc`, `--skip-proven`) also run in `Mode.lean`. Multi-proof runs buffer `ok:` lines until every proof and shard coverage succeed. All legacy Protocol `v6` envelopes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, `mla=1`) and retired `v6` shrinker pins are rejected fail-closed.
- **`--ixvm-vk <vk>` / `--aggr-vk <vk>` & `stark-export verify-v7`:** Pure-Lean zero-FFI verification path — loads no `.ixa` artifact and invokes **no Rust verifier** for batch verification (key must match `tools/formal-aiur.keys`). Standalone Pure `v7` `F9 00` envelopes can also be independently checked zero-FFI with `lake -d MultiStark exe stark-export verify-v7 --tamper-test <vk> <claims> <env>`.
- **`v7-zk` (`F9 02 00 06`) & Bound Option D2 `CertiWHIR` (`F9 04` / `F9 05`) Security Boundary in Ix 0.6.0:** Fully-bound Pure-`v7` `F9 00 00 06` (transparent), `F9 02 00 06` (`v7-zk`, pinned layout-9 VK via `vk-b2m16 *-zk` + 141 B header binding), and **bound Option D2 `CertiWHIR` `v2`** (`WhirEnvelopeHeaderV2`, `envelopeVersion = 2`: `F9 04 00 06` `< 512,000 B` / `< 500 KiB` Transparent, `F9 05 00 06` `< 560,000 B` / `< 550 KiB` `m=23` ZOOK MSB ZK `~526–530 KiB`, automatic Hop 2.5 bridging for `aggregation-v7-a` / `aggregation-v7-c`) envelopes are all verified **zero-FFI in pure Lean** by release `ix verify` (hiding proofs print `BatchVerifier.zkInProgressNotice` because no hiding proof covers the Rust/CUDA provers). Legacy unbound `v1` (`envelopeVersion = 1`) PCS-only `CertiWHIR` stubs carry no Hop-4 circuit binding and remain **rejected fail-closed (`rc=1`)** by release `ix verify` (diagnostic PCS-only checks require explicit `ix dev verify --diagnostic-pcs-only` exiting `4`).
- **`--backend ixvm-c|ixvm-a` / `--aggr-mode fixed|dynamic` / `--ixvm-compiled*`:** Prove, aggregate, and verify against the default certified `IxCCAiur`-compiled IxVM (`ixvm-c`) or isolated handwritten Aiur IxVM (`--backend ixvm-a`), with fixed-key (`--aggr-mode fixed`, `aggregation-v7-c` / `aggregation-v7-a` over 21 shapes `0..20` incl. `k=4` QuadJoin Shapes `19`–`20`) or dynamic (`--aggr-mode dynamic`, `aggregation-v7`) aggregation. Enforces `<path>.pin.json` (`ixcc-aiur-pin/1`) fail-closed (`row_cap ∈ [1, 2^39]`, `certified_build`, `certified_artifact`, `params_entry`, `fuel_erase_min`: `--preset ixvm` defaults to `fuel_erase_min = 2^61` at the full Goldilocks `row_cap = 2^39` ceiling — see [security.md](security.md) §3), runs C6-weighted `row_cap` validation on leaf proofs (`batchProofShardRowSum` / `check_proof_row_cap_weighted`), and enforces the fail-closed `2^39` aggregator guard (`FormalAggregate.checkAggregatorRowCapHfuel`). The repository pins the compiled artifact, verifying key, entry, `vk-b2m16`, and pin-file digest in `tools/formal-aiur.keys` under `ixvm-c` and `ixvm-c-pin`.
- **Bypass and prover-chosen-key flags moved to `ix dev`:** `--rust-verifier`, `--dev-keys`, `--allow-uncertified-ixvm`, `--outer-vk*`, `--outer-meta*`, `--dynamic-claim`, `--dynamic-vk`, `--linked-entry`, `--allow-dynamic-circuit`, and `--allow-linked-circuit` are rejected at parse time (exit `2`) by release `ix verify` (and `--dev-keys` / `--allow-uncertified-ixvm` are likewise moved off release `ix prove *`, `ix compress`, `ix aggregate`, `ix check vm`, and `ix shard refine`). Use `ix dev verify` / `ix dev prove` / `ix dev compress` / `ix dev aggregate` / `ix dev check-vm` for non-release testing.

### Policy gates (fail-closed by default)
- **`--aggregate` requires `--ixe` (or `--ixc`):** `ix verify --aggregate <proof>` refuses unanchored root proofs by default; supply `--ixe FILE [--ixes MANIFEST]` to bind the root to a local environment, or pass `--root-only` explicitly to check only the root hash (which names no verified constant set).
- **`--require-theorem`:** Refuse any proof whose verification route prints `theorem: none`. In 0.6.0 that includes direct compiled IxVM-C typing, aggregates, `--allow-custom-binding` without `--binding-proof`, and non-typing claims. The 84-accept-path theorem ledger ([Ix/Ledger/AcceptPaths.lean](../Ix/Ledger/AcceptPaths.lean)) tracks every accept path and pending campaign track in CI.
- **`--qrom64`** applies the additional direct-batch gates described in [claims.md](claims.md). It rejects recursive and compact proofs.
- **`ix verify --partition-only --ixe FILE --ixes MANIFEST`** checks the partition and reconstructs claim digests without checking a proof. Verification otherwise requires a proof.
- **`IX_MAX_PROOF_BYTES`** sets a positive input limit in bytes for proof files and stored wrappers. The default is 192 MiB. Wire decoders can enforce smaller limits.
- **`IX_AIUR_CIRCUIT_VERDICT=1`** runs the interpreter with deferred equalities enabled. Ordinary `ix check vm` skips those checks and exits `4` (`partial`). Neither execution mode produces a proof.
- **`--binding-proof <proof>`:** Verify a `Binding` proof alongside typing proofs to discharge a custom role table without weakening policy. For non-default role tables, pinned literal-support roles (`Role.pinnedToReference`, e.g. `String.ofList`) are also enforced against the default role table (using `--binding-env`, `--ixe`, or the store) unless `--allow-custom-literal-support` is passed, matching `ixck check`.
- **`--allow-custom-literal-support`:** With `--binding-proof` on a non-default role table, accept custom literal-support bindings (checked by type only, keeping `True` and `True.intro` pinned fail-closed — role-table bytes are still required via `--binding-env` or `--ixe`) and emit a warning.
- **`--binding-env <file.ixe>`:** Run diagnostic off-circuit kernel table admission (does **not** waive `--allow-custom-binding`) and supply role-table bytes for pinned literal-support verification.
- **`--allow-custom-binding`:** Accept a non-default role binding without `--binding-proof`, or a custom literal class.
- **`--allow-axioms` / `--allow-assumptions` / `--allow-assumed-binding`:** Opt into extra axioms, undischarged assumption trees, or assumed bindings.
- **`--allow-eval-claim` / `--allow-contains-claim` / `--allow-reveal-claim` / `--allow-binding-claim`:** Opt into non-typing claim kinds. Shape-18 Mode 2 equality-reflection roots (`EvalDischargedClaim`, validators `14`/`15`) require `--allow-eval-claim` and explicitly report `theorem: none` (distinct from direct typing validators `3`/`4`). Standalone and paired frontend `ElabClaim` routes (`--allow-elab-claim`, `--elab-proof`) are classified as non-release (`.dev`) in [`Ix/Ledger/AcceptPaths.lean`](../Ix/Ledger/AcceptPaths.lean) and documented under `ix dev verify` (§6).

### Rejected trust-altering environment variables and removed disk caches
Deleted disk-cache environment variables (no longer read):
- `IX_KEY_CHECK_CACHE` / `IX_NO_KEY_CHECK_CACHE` and `IX_TABLE_ADMISSION_CACHE` / `IX_NO_TABLE_ADMISSION_CACHE` (disk caches deleted; every key check runs in-process).

Release `ix verify` **fails closed with exit `2`** if any of the following **26** trust-affecting environment variables (`verifyForbiddenEnvVars` in [`Ix/Cli/FormalAiur.lean`](../Ix/Cli/FormalAiur.lean)) is set to a non-empty value (committed release pins come from embedded `tools/formal-aiur.keys` and `tools/ixvm-c.pin.json`; supply explicit CLI flags instead):
- **IxVM, aggregation, verifier, and prover variables (18):**
  - `IX_IXVM_COMPILED_ARTIFACT` (`--ixvm-compiled`), `IX_IXVM_COMPILED_PIN` (`--ixvm-compiled-pin`), `IX_IXVM_COMPILED_PIN_DIGEST` (`--ixvm-compiled-pin-digest`), `IX_IXVM_COMPILED_DIGEST` (`--ixvm-compiled-digest`), `IX_IXVM_COMPILED_VK_DIGEST` (`--ixvm-compiled-vk-digest`)
  - `IX_AIUR_ARTIFACT` (`--aiur-artifact`), `IX_AIUR_ARTIFACT_DIGEST` (`--aiur-artifact-digest`)
  - `IX_AGGR_ARTIFACT` (`--aggr-artifact`), `IX_AGGR_ARTIFACT_DIGEST` (`--aggr-artifact-digest`), `IX_AGGR_FIXED_IXVM_VK` (`--aggr-mode fixed|dynamic`)
  - `IX_VERIFIER_ARTIFACT` (`--verifier-artifact`), `IX_VERIFIER_ARTIFACT_DIGEST` (`--verifier-artifact-digest`)
  - `IX_AIUR_PIN`, `IX_AIUR_PIN_DIGEST`, `IX_AIUR_ALLOW_UNSIGNED_PIN`, `IX_AIUR_ADVICE`, `IX_AIUR_CIRCUIT_VERDICT`, `IX_PROVER_EXECUTOR`
- **Frontend circuit artifact variables (4):**
  - `IX_FRONTEND_PARSE_ARTIFACT`, `IX_FRONTEND_ELAB_STX_ARTIFACT`, `IX_FRONTEND_ELAB_ARTIFACT`, `IX_FRONTEND_IXON_LITE_ARTIFACT` (`--frontend-artifact`)
- **Outer directory override variable (1):**
  - `IX_TILING2_OUTER_DIR` (`--outer-vk` / `--outer-meta`, `ix dev verify` only)
- **Ambient path and default-binding variables (3):**
  - `IX_DEFAULT_BINDING_PROOF` (`--binding-proof`), `IX_AIUR_CACHE` (`--ixvm-compiled` / `--aggr-artifact` / `--ixvm-vk` / `--aggr-vk`), `IX_ROOT` (`--ixvm-compiled` / `--aggr-artifact` / `--ixvm-vk` / `--aggr-vk`).

### Consumer trust boundary & 5-step self-compile / audit workflow

Human-readable Lean constant names stored in `.ixe` metadata are **unauthenticated display names**: all kernel and STARK proofs bind content-addressed anonymous `64 B` `B2M16` Ixon hashes, and user-axiom sets (when `--allow-axioms` is used) collapse to the single 64-byte `B2M16` `Ix.AssumptionTree` root digest. To audit a theorem end-to-end without trusting display metadata:

1. `ix compile MyModule.lean --out mymod.ixe` — self-compile the Lean source and resolve the anonymous `128-hex` `B2M16` address with `ix env addr MyModule.myTheorem --ixe mymod.ixe`.
2. `ixck check mymod.ixe` — independently verify the `.ixe` with the standalone certified kernel.
3. `ix prove claim --claim "$(ix claim check "$ADDR")" --ixe mymod.ixe` — prove the committed claim under Pure Protocol `v7` (or use `ix shard split` + `ix prove env --aggregate` for a whole `CheckEnv`).
4. `ix verify <proof>` checks the Pure `v7` proof and reports its scope. Add `--require-theorem` to reject routes with open obligations, including default compiled typing and aggregation.
5. For a Pure `v7` `CheckEnv` aggregate root (`IXV7AG0\0` / `F9 00 00 06` / `F9 02 00 06`) or bound Option D2 `CertiWHIR` `v2` proof (`F9 04 00 06` `< 512,000 B` Trans / `F9 05 00 06` `< 560,000 B` ZK), bind the proof to your self-compiled environment and shard manifest via `ix verify --aggregate --ixe mymod.ixe --ixes mymod.ixes <proof>` (or `ix verify --ixe mymod.ixe --ixes mymod.ixes <shrunk.ixp>` for bound `F9 04`/`F9 05`; multi-shard aggregates use structural roots determined by the manifest, so comparing against a plain `ix claim check-env` root will not match; `ix verify` reports exact covered vs. excluded counts—unsafe, partial, `sorryAx`, `Lean.ofReduceBool`, and `trustCompiler` constants are excluded from the claimable set). Release `ix verify` rejects legacy unbound `v1` (`envelopeVersion = 1`) WHIR PCS stubs fail-closed (`rc=1`, diagnostic inspection only under `ix dev verify --diagnostic-pcs-only`); for standalone zero-FFI pure-Lean verification of `F9 00` envelopes run `stark-export verify-v7 --tamper-test`. `ix check vm --ixe mymod.ixe` re-executes IxVM on the constants; it verifies no proof. See [claims.md](claims.md) §3 for details.

---

## 5. Legacy Pairing Group: `ix legacy`

Legacy BLS12-381 (`EP2`, ~113.4b classical limited by Cheon on Filecoin setup, 0b PQ) pairing commands are academic demonstrations, **not supported in production**, and strictly confined to `ix legacy` (see [legacy-pairing.md](legacy-pairing.md)). Legacy BN254 (`EP3`, `--bn254`, `IXL3BN1`) was removed in Ix 0.6.0 due to ~100b pairing-curve security margins:

- `ix legacy setup [--bls12-381 | --dev-srs]` — Configure Filecoin `challenge_19` KZG powers-of-tau SRS cache (`--dev-srs` exits `4` without verifying an SRS; `--curve bn254` is rejected fail-closed).
- `ix legacy aiur-key` / `ix legacy aiur-check` / `ix legacy aiur-chain-key` — Retired legacy Aiur KZG key management stubs (fail closed).
- `ix legacy run-stages` — Retired legacy Aiur L3 compression stage runner (fails closed).
- `ix legacy compress` — Legacy BLS12-381 pairing compression (`--backend ixvm-a` + `--bls12-381` / `--aiur-stages`, `--dev-srs`; fails closed as retired).
- `ix legacy verify` — Legacy BLS12-381 pairing verification (`--backend ixvm-a` + `--l3-verifier`, `*-digest` pins; `IXL3BN1` rejected fail-closed as retired; `--dev-srs` prints development-only notice and exits `4`).

---

## 6. Developer & Diagnostics Group: `ix dev`

Non-release bypass verifiers/producers, diagnostics, benchmarking, and P2P commands live exclusively under `ix dev`:

- `ix dev verify [flags] <proof...>` — Non-release developer verifier (prints `[DEV — NOT A RELEASE VERIFIER]`) supporting bypass flags (`--rust-verifier`, `--dev-keys`, `--allow-uncertified-ixvm`, `--diagnostic-pcs-only` for standalone `CertiWHIR` `F9 04`/`F9 05` PCS proximity diagnostics exiting `4`), custom outer chains (`--outer-vk*`, `--outer-meta*`), prover-chosen dynamic-circuit claims (`--dynamic-claim`, `--dynamic-vk`, `--linked-entry`, `--allow-dynamic-circuit`, `--allow-linked-circuit`), and frontend `ElabClaim` routes (`--allow-elab-claim`, `--elab-proof`, classified as `.dev` / non-release in [`Ix/Ledger/AcceptPaths.lean`](../Ix/Ledger/AcceptPaths.lean); rejects `fullCompiler = true`).
- `ix dev margin <export|verify>` — Developer variant of `ix margin export` and `ix margin verify` enabling `--dev-keys`, `--allow-uncertified-ixvm`, and `--rust-verifier` alongside `--proof` (not production-secure).
- `ix dev prove <claim|env|binding|elab>` / `ix dev compress` / `ix dev aggregate` / `ix dev check-vm` — Non-release producer and execution counterparts accepting `--dev-keys` and `--allow-uncertified-ixvm` alongside standard flags.
- `ix dev bench <run|compare|report|bmf|fetch-main|plots|ci>` — Benchmark runner and reporting (supports `--env-mode compress` with `stark` / `stark-zk` Endpoint 1 modes and `--ixvm-backend ixvm-c|ixvm-a`).
- `ix dev codegen [--check] [-o <dir>]` — Regenerate or verify formal generated code and `KernelRoleSpec.lean`.
- `ix dev validate-lean <file.lean | --ixe <file>>` — Validate Lean-side compilation, serde, projection/reader fidelity, and decompilation invariants.
- `ix dev diff <old.ixe> <new.ixe>` — Structured root-caused diff of two `.ixe` environments (`-v/--verbose`, `--meta`, `--json`).
- `ix dev decompile <file.ixe>` — Decompile an `.ixe` environment back to Lean constants (`--json`, `--bench-out`/`--bench-name`).
- `ix dev compile-export <file.ndjson>` — Compile `lean4export` NDJSON exports (cross-toolchain fixtures).
- `ix dev net <serve|put|get>` — Peer-to-peer content-addressed artifact transfer over `iroh` (binary-safe `put`/`get`, `-o/--out`). A demonstration: the server has no per-peer quota and no tests.

---

## 7. Certified x86-64 Compiler: `ixcc`

`ixcc` (`lake -d IxCC exe ixcc`, `0` native externs) compiles Ixon closures to certified static Linux x86-64 ELFs:

| Command | Summary |
|---|---|
| `ixcc compile <closure.ixe> [--equations eq.json] --root <target> [flags]` | Compile with fail-closed certificate replay (`--rc auto\|on`, `--opt`/`--no-opt`, `--isa base\|modern\|avx512`, `--nat-cells`, `--exe <out> [--embed-cert\|--no-embed-cert] [--stdin\|--stream]`, `-o <obj.o>`, `--emit-cert <file>`). The default certification level is grounded (`--grounded`), and `--embed-cert` is enabled by default for `--exe`, emitting unified Mode `0x03` (`--isa base\|modern`) or Mode `0x04` (`--isa avx512`, carrying `IsaTarget` + `requiredFeatures` bitmask) self-verified `.ix.cert` executables. Retired flags (`--rc off`, `--machine`, `--shape-only`, `--cert-mode`) fail closed (exit 2); pass `--replay-only` (with `--no-embed-cert` for bare executables) for replay-only verification. Multi-core static `seccomp`-confined ELFs are built via `ixcc thread-exe` (`--threads 1..64`). The command prints the level it reached. |
| `ixcc check-cert <closure.ixe> [--equations eq.json] --root <target> --cert <file> [--stdin] [--nat-cells]` | Independently recheck an emitted compilation certificate for an object target (including `--stdin` `ByteArray` targets). `check-cert` performs replay-only certificate checking (skips grounding, `checkSeedClosure`, `checkCanonicalRelevance`, and `NatLib` gates; use `ixcc verify-exe` for grounded executable verification). |
| `ixcc verify-exe <elf-bin> [--expect-target <addr>] [--expect-env <addr>]` | Verify an embedded certificate inside a standalone `--exe --embed-cert` ELF binary. |

---

## 8. `Ix 0.6.0` Wire-Tag Reference (`IxVersion = [0x00, 0x06]`, 93-Slot `TagRegistry`)

All versioned wire headers in Ix 0.6.0 are registered in exact 1:1 Lean↔Rust parity (`93` `ObjectTag` variants / `79` wire mappings) between [`Ix/TagRegistry.lean`](../Ix/TagRegistry.lean) and [`crates/ixon/src/tag_registry.rs`](../crates/ixon/src/tag_registry.rs). Key active `0.6.0` proof, artifact, Merkle, and PQ-signature tags:

| Wire Tag (Hex) | `ObjectTag` Variant | Purpose / Size Cap in Ix 0.6.0 |
| --- | --- | --- |
| `F9 00 00 06` | `certiFriV7_128` | Pure Protocol `v7` transparent Multi-STARK (`Fp^5` + `BLAKE2b-512`, `CDHZ25` 128-bit PQ QROM) |
| `F9 02 00 06` | `certiFriV7_128Zk` | Pure Protocol `v7-zk` hiding Multi-STARK (`64 B` leaf salts, layout-9 pinned VK) |
| `F9 04 00 06` | `certiWhirV7_128` | Bound Option D2 `CertiWHIR` `v2` Transparent (`WHIR-in-WHIR`, strict `< 512,000 B` / `< 500 KiB`) |
| `F9 05 00 06` | `certiWhirV7_128Zk` | Bound Option D2 `CertiWHIR` `v2` ZOOK MSB ZK (`m=23`, strict `< 560,000 B` / `< 550 KiB`, `~526–530 KiB`) |
| `F9 20` | `slhDsaBlake2b256s` | `BlackQuartz` Cat-5 PQ signature (`SLH-DSA-BLAKE2b-256s`) |
| `F9 21` | `slhDsaShake256s` | `BlackQuartz` Cat-5 PQ signature (`SLH-DSA-SHAKE-256s`) |
| `F9 22` | `mlDsa87CoSig` | `CertiMLDSA` FIPS 204 Cat-5 lattice co-signature (`ML-DSA-87`) |
| `F8 40` | `hcbptInclusionProof` | `Hcbpt512` hash-chain BPT inclusion proof (`BLAKE2b-512`) |
| `F8 41` | `hcbptNonInclusionProof` | `Hcbpt512` hash-chain BPT non-inclusion proof (`BLAKE2b-512`) |
| `F8 42` | `hcbptPrefixListingProof` | `Hcbpt512` hash-chain BPT prefix-listing proof (`BLAKE2b-512`) |
| `E9 08 00 06` | `b2m16Outboard` | `B2M16` (`BLAKE2b-512`) verified streaming outboard tree |
| `E9 09 00 06` | `binaryCert` | `IxCC` unified binary certificate trailer (`UnifiedBinaryCertV1`, `ELF64 \|\| E9 09`) |
| `E8 11 00 06` | `accFfiClaim` | Argument-Carrying FFI (`AccFfi`) claim envelope |
| `E9 17 00 06` | `accFfiArtifact` | Argument-Carrying FFI (`.ixffi`) certified blob artifact bundle |

*(Retired tags rejected fail-closed everywhere: Protocol `v6` `F8 00 00 06`, `IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`; BN254 `EP3` `IXL3BN1\0`; unbound `v1` `CertiWHIR` `envelopeVersion = 1` stubs.)*

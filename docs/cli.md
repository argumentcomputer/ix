# CLI Reference (Ix 0.5)

Ix 0.5 exposes two primary user executables — **`ixck`** (standalone certified kernel checker) and **`ix`** (compiler, prover, aggregator, shrinker, verifier, and margin tooling) — plus the **`ixcc`** certified x86-64 compiler (`IxCC/`).

## 1. Standalone Kernel Checker: `ixck`

`ixck` links only the certified kernel and minimal CPU support (no prover, no networking, no CUDA).

| Command | Summary |
|---|---|
| `ixck check <file.ixe> [flags]` | Admit and check a complete `.ixe` environment with the certified kernel (`Ix.Kernel.Admission.checkBytes`). Use `--host-out <file.ixhc>` or `--host-store` to persist a canonical `IXHC` v1 host admission receipt, and `--allow-custom-literal-support` to release string-literal pins (while keeping `True`/`True.intro` pinned). |
| `ixck verify-host <addr> <file.ixe> [--statement-file <file.ixhc>]` | Rehash and replay a persisted `IXHC` v1 host admission receipt against `<file.ixe>` and verify exact statement equality under the current `Ix.SpecDigest`. |

*(Deprecated aliases `ix check-lean` and `ix verify-host` remain in `ix` for one release and print a deprecation notice to stderr.)*

## 2. Core `ix` Commands

| Command | Summary |
|---|---|
| `ix compile <Mod\|--file> [--out <file.ixe>]` | Compile Lean 4 declarations into a canonical, role-bound Ixon `.ixe` artifact using the certified compiler (`Ix.Cert.compileReport`). |
| `ix elab <source.ix> [flags]` | Parse and elaborate a `.ix` frontend source file, emitting canonical `Ixon.ElabClaim` bytes (`--claim-out`), `.ixe` output (`--out`), `Stx` wire stream (`--stx-out`), or fail-closed verifying an existing `ElabClaim` (`--verify-claim`). |
| `ix shard <file.ixe> --out <file.ixes> [--max-ram G]` | Partition a `.ixe` environment into prover shards sized for host RAM and GPU budgets. |
| `ix claim <subcommand>` | Persist a canonical `Ix.Claim` in `~/.ix/store/` and print its 64-hex BLAKE3 digest. Subcommands: `check`, `check-env`, `contains`, `reveal`, `eval`, `catalog` (use `ix prove-binding` for `Binding` claims). |
| `ix tree <env\|canonical> ...` | Build and persist canonical Merkle trees (`Ix.AssumptionTree`) in `~/.ix/store/`. |
| `ix margin <export\|prove\|verify>` | Curate ≤ 256-constant canonical export tables and generate/verify **257-byte** (`≤ 262 B`) Merkle inclusion proofs (see §3). |
| `ix prove <claim\|--ixe ... --ixes ... --aggregate>` | Prove a single claim or prove and aggregate an entire sharded `.ixe`/`.ixes` environment (supports `--out-ixes`, `--assume-binding`, `--max-ram`, `--lanes`, `--jobs`, `--gpu-device`, `--compress stark\|stark-zk`). |
| `ix prove-binding <file.ixe>` | Prove a `Binding` claim asserting that an environment's role table satisfies this build's `Ix.SpecDigest`. |
| `ix aggregate ...` | Fold proved shards or subtrees into a single root proof (supports `--ixc <catalog-dir>`, `--plan-only`, `--subtree <slot>`, `--structural-above N`, `--wrap-root`). |
| `ix catalog ...` | Inspect and manage multi-toolchain `.ixc` proof catalogs. |
| `ix compress --stark\|--stark-zk <root-proof>` | Shrink an aggregate `CheckEnv` or `Catalog` root into a compact transparent Endpoint 1 STARK (`IXSTARK6` v3). Pass `--compact` for `ULTRA_COMPACT_400KB_ZK`, `--gpu-device N` on CUDA builds, or `--dev-keys` for unpinned development keys. |
| `ix verify [flags] <proof...>` | Verify single, aggregate, catalog, dynamic-link, or shrunk STARK proofs under fail-closed claim policy (see §4). |
| `ix addr-of` / `ix name-of` / `ix pack` / `ix merge` / `ix check` | Store inspection, name/address lookup, bundle packing, and environment utilities. |
| `ix serve` / `ix connect` | Peer-to-peer object/proof transfer over `iroh` (Linux builds with `net`). |

## 3. Amortized Margin Proofs: `ix margin`

`ix margin` operates on sorted canonical Merkle trees bound to a committed `CheckEnv` root:

| Subcommand | Wire format & budget | Key flags |
|---|---|---|
| `ix margin export` | Canonical JSON table of ≤ 256 constants (depth ≤ 8); optionally persists `Ix.AssumptionTree` into `~/.ix/store/<root>` | `--ixe <file>` + `--consts` / `--consts-file` (or `--leaves <hex,...>`), `--max <1..256>`, `--root <hex>`, `--proof <agg-proof>`, `--out <file.json>`, `--no-store` |
| `ix margin prove <target>` | Path-only: `[index:1B][siblings:depth×32B]` = **257 B** for 256 constants (`≤ 262 B`). With `--embed-leaf` (≤ 128 constants, depth ≤ 7): `[index:1B][leaf:32B][siblings:depth×32B]` = **257 B** (`≤ 262 B`). | `--table <file.json>` (or `--ixe`/`--leaves`), `--embed-leaf`, `--out <file.ixmp>` |
| `ix margin verify <proof>` | Decodes raw binary file or hex string and checks canonical Merkle inclusion | `--root <hex>` / `--proof <agg-proof>` / `--table <file.json>`, `--leaf <hex>` or `--const <name>` (`--ixe` or `--table`), `--embed-leaf` |

## 4. `ix verify` Safety Gates and Verification Modes

### Verifier backend selection
- **Default:** Dual agreement of the Lean verifier (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`), pure-Lean production verifier (`PinnedVerifier.verifyBytesPinnedProduction`), and Rust verifier against keys pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys).
- **`--ixvm-vk <vk>` / `--aggr-vk <vk>`:** Pure-Lean production path — loads no `.ixa` artifact and invokes **no Rust verifier** for batch verification (key must match `tools/formal-aiur.keys`).
- **`--ixvm-compiled <path.ixa>` / `--ixvm-compiled-pin <pin.json>` / `--ixvm-compiled-digest <hex>` / `--ixvm-compiled-vk-digest <hex>`:** Verify standalone direct `IXAIUR2` proofs against a certified `IxCCAiur`-compiled IxVM artifact (`ixcc-aiur --certified-build --preset ixvm`); enforces `<path>.pin.json` fail-closed (`row_cap ∈ [1, 2^39]` — matching `verifyBatchBytesPinnedWithCap (2^30)` on the shipped `2^55`-fuel artifact, see [security.md](security.md) §3 — `certified_build`, `certified_artifact`, `params_entry`, `fuel_erase_min >= 2^55`) and any pinned `ixvm-c` digests. May be paired with `--ixvm-vk` on the pure-Lean zero-FFI compiled path; pass `--allow-uncertified-ixvm` only to opt in to uncertified compiled artifacts. Note: `--ixvm-compiled` is standalone-only and cannot be combined with `--aggregate`, `--lanes`, or `--compress` (`ProveCmd.lean`); whole-library sharded proving and aggregation (`Init+Std`, full `Mathlib`) use the pinned formal IxVM artifact (`tools/formal-aiur.keys`) with compiled CUDA trace writers (`IX_FORMAL_COMPILED_TRACE=1`).
- **`--rust-verifier`:** Rust verifier alone (incompatible with `--ixvm-vk` / `--aggr-vk`).
- **`--dev-keys`:** Accept unpinned development `IXSTARK6` v3 proofs (prints warning; not production-secure).

### Policy gates (fail-closed by default)
- **`--binding-proof <proof>`:** Verify a `Binding` proof alongside typing proofs to discharge a custom role table without weakening policy.
- **`--binding-env <file.ixe>`:** Run diagnostic off-circuit kernel table admission (does **not** waive `--allow-custom-binding`).
- **`--allow-custom-binding`:** Accept a non-default role binding without `--binding-proof`, or a custom literal class.
- **`--allow-axioms` / `--allow-assumptions` / `--allow-assumed-binding`:** Opt into extra axioms, undischarged assumption trees, or assumed bindings.
- **`--allow-eval-claim` / `--allow-contains-claim` / `--allow-reveal-claim` / `--allow-binding-claim`:** Opt into non-typing claim kinds.
- **`--dynamic-claim <claim> --dynamic-vk <vk> [--allow-dynamic-circuit ...] [--allow-linked-circuit ... --linked-entry ...]`:** Host-validated external VK admission for dynamic-linking claims.
- **`--allow-legacy`:** Required to verify any legacy pairing proof (`--l3-verifier`, `--aiur-gl`, `--aiur-chain`).

### Opt-in disk caches (off by default)
- `IX_KEY_CHECK_CACHE=1`: Cache validated verifying-key checks on disk.
- `IX_TABLE_ADMISSION_CACHE=1`: Cache diagnostic `--binding-env` kernel table admission results on disk.

## 5. Legacy Pairing Group: `ix legacy`

All pairing-based BN254 (~100b classical, 0b PQ) and BLS12-381 (~113.4b classical limited by Cheon on Filecoin setup, 0b PQ) commands are academic demonstrations, **not supported in production** (see [legacy-pairing.md](legacy-pairing.md)):

- `ix legacy setup` — Download/verify KZG powers-of-tau SRS files.
- `ix legacy aiur-key` / `ix legacy aiur-check` / `ix legacy aiur-chain-key` — Manage legacy Aiur `CompressGL` / GL-to-BN keys.
- `ix legacy run-stages` — Execute single-process Aiur L3 compression stage manifests.
- `ix legacy compress` — Alias for pairing modes of `ix compress` (prints legacy notice).
- `ix legacy verify` — Alias for pairing modes of `ix verify` (requires `--allow-legacy`).

## 6. Developer & Diagnostics Group: `ix dev`

Developer-facing commands are grouped under `ix dev` (top-level aliases remain for compatibility):

- `ix dev bench` — Benchmark runner (supports `--env-mode compress` with `stark` / `stark-zk` Endpoint 1 modes).
- `ix dev codegen` — Regenerate/check formal generated code and `KernelRoleSpec.lean`.
- `ix dev validate-lean` — Validate Lean-side compilation/kernel invariants.
- `ix dev diff` / `ix dev decompile` — Diff or decompile `.ixe` artifacts.
- `ix dev compile-lean` / `ix dev compile-export` — Compile Lean environments or `lean4export` NDJSON exports (cross-toolchain fixtures).

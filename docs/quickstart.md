# Quickstart (Ix 0.6.0 "Bourbaki")

This walkthrough takes a Lean 4 (`v4.37.1`) module (or `.ix` frontend source) through content-addressed `64 B` `B2M16` compilation (`ix compile` / `ix elab`), standalone kernel checking (`ixck`), Pure Protocol `v7` Multi-STARK proving and aggregation (`ix prove` / `ix-prover`), verification (`ix verify` / `stark-export verify-v7`), bound Option D2 `CertiWHIR` compression (`ix compress` / `ix-prover`: `F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` `m=23` ZK), and **513-byte** `B2M16` Merkle margin proofs (`ix margin`).

Assume `.lake/build/bin` is on your `PATH` (see [install.md](install.md); `ix --version` and `ixck --version` both print `4.37.1|0.6.0`).

## 1. Compile a Lean Environment to Ixon

Compile a Lean source file with the certified Lean-to-Ixon compiler. The
argument is a path to a `.lean` file, not a module name:

```sh
ix compile MyModule.lean --out mymod.ixe
```

The file must be inside a Lake project (a `lake-manifest.json` at or above
it): `ix compile` first runs `lake build` for the file's module, and fetches
the Mathlib cache if the project depends on Mathlib. Pass `--no-build` to
skip that step when the imports are already built. Without a selector the
whole import environment is compiled; `--local` compiles only the
declarations of the file and their dependencies, and `--consts A,B` compiles
the named constants and their dependencies. For a selected closure the
command also writes `mymod.ixe.equations.json`, which `ixcc` reads.

`mymod.ixe` is a canonical, content-addressed environment with role bindings
attached. The examples below assume the file declares
`theorem MyModule.myTheorem`.

For a `.ix` source, emit an `ElabClaim` and replay it with the native Ix frontend.
A match checks the source and output commitments. It gives no typing judgment or
agreement with Lean. The separate certified frontend circuits do not run here,
and `ix verify` does not accept an `ElabClaim`.

```sh
ix elab mymod.ix --out mymod.ixe --claim-out mymod.claim
ix elab mymod.ix --verify-claim mymod.claim
```

`ixck check` does not accept the `mymod.ixe` that `ix elab` writes over the default prelude, so the
sequence above does not continue into step 2. The seeded prelude is not Lean's `Init`: `Char` and 19
primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.pred`, `Nat.beq`,
`Nat.ble`, `Char.ofNat`, `Char.toNat`, `Char.utf8Size`, `String.length`, `String.utf8ByteSize`,
`String.isEmpty`, `String.append`, `String.push`, `String.singleton`, `String.back`) are axioms in
every such environment, and order relations and `Decidable` instances are added as axioms when the
source uses them. IxCK declines each as a non-standard axiom, or blocks it on `Char`, and blocks
every declaration that depends on one. It also rejects some of the prelude's own auxiliary
declarations (`True.rec`, `False`, several `_ctorIdx` definitions), so `ixck check` exits 3 even for
a source that uses none of the axioms. `ix elab` prints these axioms when it writes the file.

A source that declares everything it uses elaborates with `--no-prelude`, and IxCK then checks each
declaration. Not every such module passes at this version. A unary-naturals type, a pair type and
definitions over them are accepted. An enumeration (two constructors without fields) and a `Prop`
inductive whose only constructor has no fields are not: the recursor the frontend writes for them
is not the one IxCK generates. `ix elab` attaches no role binding, so even a clean run is a partial
check (exit 4): the per-declaration checks pass and the whole-artifact admission does not run.

```sh
ix elab selfcontained.ix --no-prelude --out selfcontained.ixe
ixck check selfcontained.ixe    # per-declaration checks only; exit 4
```

The steps below use the `ix compile` output.

## 2. Check Directly with the Standalone Certified Kernel (`ixck`)

Run `ixck check` to verify the complete environment with the certified kernel (zero prover, zero CUDA):

```sh
ixck check mymod.ixe
```

To emit and later replay a canonical host admission receipt (`IXHC` v2 by default, binding the checker executable digest, reference table, pin policy, limits, and main partition; pass `--host-v1` / `--v1` for legacy v1):

```sh
ixck check mymod.ixe --host-out mymod.ixhc
ixck verify-host <reported-statement-address> mymod.ixe --statement-file mymod.ixhc
```

*(Note: `ix check kernel` is an identical alias for `ixck check` inside the `ix` binary; prefer standalone `ixck` when you want zero prover/CUDA linkage.)*

## 3. Prove a Single Constant on CPU

From a trusted build, look up the constant's content address, persist a `Check` claim, prove it and verify it. Proving can build and cache the pinned IxVM-C artifact in `.lake/aiur/` when run in a matching checkout. This can take tens of minutes. Verification reads the cache without compiling or publishing artifacts. If the cache is empty, supply `--ixvm-compiled <artifact.ixa>` with matching authenticated pin metadata. Keep `IX_ROOT`, `IX_AIUR_CACHE` and artifact-path environment overrides out of the release verification process.

```sh
ADDR=$(ix env addr MyModule.myTheorem --ixe mymod.ixe)
CLAIM=$(ix claim check "$ADDR")
ix prove claim --claim "$CLAIM" --ixe mymod.ixe > proof.log
PROOF=$(tail -n 1 proof.log)
ix verify "$PROOF"
```

Compare `ADDR` to the address from your own trusted build before accepting
the result. Names in a supplied file are unauthenticated metadata. Verification
binds the anonymous address. The default compiled path reports open theorem
assumptions, as detailed in [claims.md](claims.md).

## 4. Prove and Aggregate a Whole Environment

For larger modules or libraries (e.g. `Init`, `Std`, or Mathlib), partition the environment into shards and run the sharded prover + aggregation tree in one command:

```sh
# 1. Partition constants for the machine's RAM and GPU budget
ix shard split mymod.ixe --out mymod.ixes

# 2. Prove all shards and fold into one CheckEnv aggregate root
export AIUR_LANES_CACHE_DIR=$PWD/cache
ix prove env mymod.ixe --ixes mymod.ixes --aggregate \
  --out-ixes mymod-proven.ixes > prove.out 2> prove.err

ROOT_PROOF=$(tail -n 1 prove.out)
```

On a CPU-only machine, pass `--jobs N` to run CPU lanes. On a GPU host, set `AIUR_GPU_TRACE=generated` (or `compiled+generated` with `IX_FORMAL_COMPILED_TRACE=1`) and see [hardware.md](hardware.md).

## 5. Verify the Aggregate Root

```sh
ix verify --aggregate --ixe mymod.ixe --ixes mymod-proven.ixes "$ROOT_PROOF"
```

What `ix verify` enforces by default:
- **Pinned Pure `v7` keys:** Verifying keys must match [`tools/formal-aiur.keys`](../tools/formal-aiur.keys) (`parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28`, with `vk-b2m16`, `*-vk64`, and `*-zk-vk64` 64-byte digests). Legacy Protocol `v6` (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, `mla=1`) envelopes are rejected fail-closed.
- **Lean verification** uses `BatchVerifier.Mode.lean` with pinned keys. For transparent v7 verification, the explicit `--ixvm-vk` and `--aggr-vk` paths use the appropriate layout-8 keys. The supplied-key tools below check a different boundary.
- **Fail-closed claim policy:** Only unconditional `Check` / `CheckEnv` claims under the default role table (or a table backed by `--binding-proof`) and the standard three Lean axioms are accepted without explicit `--allow-*` flags. See [claims.md](claims.md).

## 6. Compress to Bound Option D2 `CertiWHIR` (`F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` ZK)

The v7 compression path uses bound Option D2 CertiWHIR envelopes. The transparent size limit is 512,000 bytes and the ZK limit is 560,000 bytes. The end-to-end 128-bit QROM claim remains [open](claims.md#what-the-single-digest-result-establishes). Legacy Protocol v6 compression is retired.

For the GPU example, put a CUDA-enabled `ix-prover` binary on `PATH` and set `HOP25_DIR` to the matching bundle directory. The example requires a one-shard v7 root. The fixed verifier checks the artifact and its bus layout. A multi-shard root cannot be passed to this bundle. Direct Hop 3 admission also depends on the key fitting the verifier ROM.

```sh
# Compress and verify a compatible root
SHRUNK=$(ix compress --mode stark-zk "$ROOT_PROOF")
ix verify --aggregate --ixe mymod.ixe --ixes mymod-proven.ixes "$SHRUNK"

# Generate a root and both WHIR envelopes on the GPU
ix-prover e2e-prove --ixe mymod.ixe --ixes mymod.ixes \
  --ixvm ixvm-c.ixa --aggr aggr-v7-c.ixa --out-dir ./out \
  --protocol v7 --v7-arity 16 --device 0 --max-ram-gib 180 \
  --hop25-dir "$HOP25_DIR" --whir-terminal both --whir-preset cdhz25

# Independently verify the Pure v7 F9 00 root (Rust + pure-Lean zero-FFI)
ix-prover v7-check ./out/aggr.vk.bin ./out/root_claims.bin ./out/root_v7_envelope.bin
lake build multiStark/stark-export
MultiStark/.lake/build/bin/stark-export verify-v7 --tamper-test \
  ./out/aggr.vk.bin ./out/root_claims.bin ./out/root_v7_envelope.bin

# Check the terminal proofs under the requested preset and mode
ix-prover whir-check cdhz25 zk ./out/terminal_whir_cdhz25_zk.bin
ix-prover whir-check cdhz25 transparent ./out/terminal_whir_cdhz25_transparent.bin
```

Both `ix-prover v7-check` and `stark-export verify-v7` verify the batch body against the supplied key and framed claim rows. Authenticate both inputs independently. The `whir-check` diagnostic verifies a bound v2 envelope against the digests in its own header. Its optional `--qpow N` requires an exact match with the validated header. Use `ix verify` to check a stored proof against an independently chosen environment.

A ZK WHIR terminal and a hiding v7 root are separate options. To check a hiding v7 root, run the producer with `--protocol v7-zk` and a fresh `--out-dir ./out-zk`. Use that run's layout-9 key and F9 02 envelope.

```sh
ix-prover v7-check --zk ./out-zk/aggr_zk.vk.bin ./out-zk/root_claims.bin ./out-zk/root_v7_zk_envelope.bin
```

*(Legacy BLS12-381 pairing proofs remain quarantined strictly under `ix legacy`; legacy BN254/`EP3` was removed in Ix 0.6.0. See [legacy-pairing.md](legacy-pairing.md).)*

## 7. Amortized 513-Byte `B2M16` Margin Proofs (`ix margin`)

A margin table is a sorted canonical `B2M16` (`64 B` `BLAKE2b-512`) Merkle tree over at most **256 constants** (depth ≤ 8). A constant in the table is proved included in **513 bytes** at depth 8 (`1`-byte leaf index + `8 × 64`-byte siblings, inside the 524-byte `B2M16` margin budget).

Binding a table to a proof has a limit in 0.6.0. `margin export --proof` and `margin verify --proof` require the table's root to equal the root in the `CheckEnv` claim, and that root covers every claimable constant of the proven environment. So the table must be the whole claimable set of that environment, which must have at most 256 constants. A curated subset of a larger environment (for example 256 chosen theorems of a library) is refused with "commits to CheckEnv root ..., which does not match exported table root ...". Two flows work:

- prove an environment of at most 256 claimable constants and export its whole table (omit `--consts` and `--consts-file`);
- or export any curated table without `--proof`, and establish its root by other means before passing it with `--root`. In that case the commands check Merkle inclusion only and say so.

```sh
# 1. Export the table of an environment with at most 256 claimable constants,
#    bound to its CheckEnv root
ix margin export --ixe mymod.ixe \
  --proof "$ROOT_PROOF" --out margin256.json

# 2. Generate a compact 513-byte B2M16 inclusion proof for one constant
ix margin prove --table margin256.json MyModule.myTheorem --out theorem.ixmp

# 3. Verify the backing CheckEnv proof and the inclusion against its root
ix margin verify --proof "$ROOT_PROOF" --table margin256.json \
  --const MyModule.myTheorem theorem.ixmp
```

`margin export --proof` cryptographically verifies the backing `CheckEnv` proof and checks that its root matches the table before recording it.
`margin verify --proof` checks the backing proof and its claim policy before
using that root (and forwards `--ixe`, `--ixes`, `--backend`, and `--aggr-mode`).
Checking only an unauthenticated `--root` or `--table` without `--proof` prints
`inclusion-only (UNAUTHENTICATED ROOT)` and exits `6`. Compare the leaf address
with your trusted compile. A name lookup in a supplied table cannot authenticate it.

If the reader holds only the root (and not the 64-byte `B2M16` leaf address), export up to **128 constants** (`--max 128`) and pass `--embed-leaf` to `ix margin prove` and `ix margin verify` (`1`-byte index + `64`-byte leaf + `7 × 64`-byte siblings = **513 bytes** `≤ 524 B`).

To build a `Reveal` claim committing to specific fields of a committed constant (`$COMM_ADDR`), write a JSON file encoding `Ix.RevealConstantInfo` (tagged by `"variant"` in `{defn, recr, axio, quot, cPrj, rPrj, iPrj, dPrj, muts}`) and pass `--info` (optionally with `--binders "$BINDERS_ADDR"`):

```sh
printf '{"variant":"defn","typ":"%s"}\n' "$TYPE_ADDR" > reveal.json
ix claim reveal "$COMM_ADDR" --info reveal.json
```

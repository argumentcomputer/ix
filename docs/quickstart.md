# Quickstart (Ix 0.5.0)

This walkthrough takes a Lean 4 module (or `.ix` frontend source) through content-addressed compilation (`ix compile` / `ix elab`), standalone kernel checking (`ixck`), Multi-STARK proving and aggregation (`ix prove`), verification (`ix verify`), transparent Endpoint 1 STARK compression (`ix compress`), and 257-byte Merkle margin proofs (`ix margin`).

Assume `.lake/build/bin` is on your `PATH` (see [install.md](install.md); `ix --version` and `ixck --version` both print `4.34.1|0.5.0`).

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

To emit and later replay a canonical host admission receipt (`IXHC` v1):

```sh
ixck check mymod.ixe --host-out mymod.ixhc
ixck verify-host <reported-statement-address> mymod.ixe --statement-file mymod.ixhc
```

*(Note: `ix check kernel` is an identical alias for `ixck check` inside the `ix` binary; prefer standalone `ixck` when you want zero prover/CUDA linkage.)*

## 3. Prove a Single Constant on CPU

From a trusted self-compile, look up a constant's content address, persist a `Check` claim, prove it, and verify it. Proving and verifying on the default route load the pinned compiled IxVM-C artifact. An `ix` run from the checkout it was built in builds and caches the artifact under `.lake/aiur/` on first use, which takes tens of minutes. An `ix` copied elsewhere needs `IX_ROOT` (a checkout of the same revision), `IX_AIUR_CACHE` (a populated artifact cache) or `--ixvm-compiled <artifact.ixa>`, and stops with a message naming these otherwise:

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
- **Pinned keys:** Verifying keys must match [`tools/formal-aiur.keys`](../tools/formal-aiur.keys).
- **Multi-verifier agreement:** On IxVM and aggregation batch proofs, the Lean verifier (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`), pure-Lean production verifier (`Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction`), and Rust verifier must all accept. To run the **pure-Lean production path with zero Rust verifier**, pass `--ixvm-vk <vk>` or `--aggr-vk <vk>`.
- **Fail-closed claim policy:** Only unconditional `Check` / `CheckEnv` claims under the default role table (or a table backed by `--binding-proof`) and the standard three Lean axioms are accepted without explicit `--allow-*` flags. See [claims.md](claims.md).

## 6. Compress to a Transparent Endpoint 1 STARK

Shrink an aggregate `CheckEnv` (or `Catalog`) root into a compact transparent Protocol `v6` STARK — or an in-progress Protocol `v6-zk` STARK (not certified end to end; no privacy/hiding claim) — using `IXSTARK6` v3 (one hop by default, zero trusted setup). `ix verify` verifies the outer proof with CertiFRI's strict compact Lean verifier (`OuterCompact.outerAcceptsStrict`):

```sh
# Transparent Protocol v6 outer proof (default: --mode stark, --profile compact, --hops 1)
SHRUNK=$(ix compress "$ROOT_PROOF")
ix verify "$SHRUNK"

# In-progress Protocol v6-zk outer proof (NOT certified end to end; NO privacy/hiding claim —
# 123.7-bit single-verifier soundness only, assuming offline fixed-root facts on 4-hop keys;
# no hiding proof exists for the shipped Rust/CUDA prover; `ix verify` prints a warning).
SHRUNK_ZK=$(ix compress --mode stark-zk "$ROOT_PROOF")
ix verify "$SHRUNK_ZK"
```

A proof made with the pinned 4-hop `lean-tiling2-v1` ladder needs no extra flags. For any other `lean-tiling2-v1` chain (the format admits up to 8 hops), supply and pin the outer verifying key and metadata with `--outer-vk`, `--outer-vk-digest`, `--outer-meta`, and `--outer-meta-digest`:

```sh
ix verify "$SHRUNK" \
  --outer-vk outer.vk --outer-vk-digest <64-hex-blake3> \
  --outer-meta outer.meta.json --outer-meta-digest <64-hex-blake3>
```

`ix compress` and `ix prove env --compress` default to transparent `--mode stark`, `--profile compact` (`ULTRA_COMPACT_400KB_ZK`, `lb = 4, q = 55, qpow = 30`), and 1-hop `compiled-trace-v1` (~5 MiB); pass `--profile balanced` for `COMPACT_400KB_BALANCED` (`q = 58, qpow = 28`) and `--profile fast` for `COMPACT_400KB_FAST` (`q = 62, qpow = 24`).

The 4-hop `lean-tiling2-v1` ladder (`--hops 4`, under 500 KiB, using `lb = 5` outer profiles `q = 44/45/47`) needs a prover bundle (`bundle.json`, hop packages and fixed tables) that the repository does not ship: `tools/ep1-tiling2/` holds only the outer verifying keys and metadata that verification uses. Build a bundle with `Scripts/BuildEp1Tiling2Bundle.sh` (its header gives the inputs, including an exported aggregate root) and pass `--tiling2-bundle <DIR>` or set `IX_TILING2_BUNDLE_DIR`. Without one, `ix compress --hops 4` stops with "bundle manifest not found". Legacy pairing-based proofs (`--aiur-stages`, `--aiur-gl`, `--aiur-chain`) are strictly confined under `ix legacy`; see [legacy-pairing.md](legacy-pairing.md).

## 7. Amortized 257-Byte Margin Proofs (`ix margin`)

A margin table is a sorted canonical Merkle tree over at most **256 constants** (depth ≤ 8). A constant in the table is proved included in **257 bytes** at depth 8 (`1`-byte leaf index + `8 × 32`-byte siblings, inside Fermat's 262-byte margin budget).

Binding a table to a proof has a limit in 0.5. `margin export --proof` and `margin verify --proof` require the table's root to equal the root in the `CheckEnv` claim, and that root covers every claimable constant of the proven environment. So the table must be the whole claimable set of that environment, which must have at most 256 constants. A curated subset of a larger environment (for example 256 chosen theorems of a library) is refused with "commits to CheckEnv root ..., which does not match exported table root ...". Two flows work:

- prove an environment of at most 256 claimable constants and export its whole table (omit `--consts` and `--consts-file`); no test covers this path with a real proof, and it was not run for this release;
- or export any curated table without `--proof`, and establish its root by other means before passing it with `--root`. In that case `ix margin verify` checks Merkle inclusion only, marks the root unauthenticated, and exits `6`.

```sh
# 1. Export the table of an environment with at most 256 claimable constants,
#    bound to its CheckEnv root
ix margin export --ixe mymod.ixe \
  --proof "$ROOT_PROOF" --out margin256.json

# 2. Generate a compact 257-byte inclusion proof for one constant
ix margin prove --table margin256.json MyModule.myTheorem --out theorem.ixmp

# 3. Verify the backing CheckEnv proof and the inclusion against its root
ix margin verify --proof "$ROOT_PROOF" --table margin256.json \
  --const MyModule.myTheorem theorem.ixmp
```

`margin export --proof` cryptographically verifies the backing `CheckEnv` proof
and its claim policy before checking that the table root matches and stamping
the table. `margin verify --proof` checks the backing proof and its claim policy
before using that root (exits `0`). For repeated inclusions, pass an
independently verified root with `--root`. Checking only `--root` or `--table`
(without `--proof`) leaves that root unauthenticated by the command and exits
`6`. Compare the leaf address with your trusted
compile. A name lookup in a supplied table cannot authenticate it.

If the reader holds only the root (and not the 32-byte leaf address), export up to **128 constants** (`--max 128`) and pass `--embed-leaf` to `ix margin prove` and `ix margin verify` (`1`-byte index + `32`-byte leaf + `7 × 32`-byte siblings = **257 bytes**).

To build a `Reveal` claim committing to specific fields of a committed constant (`$COMM_ADDR`), write a JSON file encoding `Ix.RevealConstantInfo` (tagged by `"variant"` in `{defn, recr, axio, quot, cPrj, rPrj, iPrj, dPrj, muts}`) and pass `--info` (optionally with `--binders "$BINDERS_ADDR"`):

```sh
printf '{"variant":"defn","typ":"%s"}\n' "$TYPE_ADDR" > reveal.json
ix claim reveal "$COMM_ADDR" --info reveal.json
```

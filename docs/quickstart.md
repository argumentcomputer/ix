# Quickstart (Ix 0.5.0)

This walkthrough takes a Lean 4 module (or `.ix` frontend source) through content-addressed compilation (`ix compile` / `ix elab`), standalone kernel checking (`ixck`), Multi-STARK proving and aggregation (`ix prove`), verification (`ix verify`), transparent Endpoint 1 STARK compression (`ix compress`), and 257-byte Merkle margin proofs (`ix margin`).

Assume `.lake/build/bin` is on your `PATH` (see [install.md](install.md); `ix --version` reports `4.34.1|0.5.0` and `ixck --version` reports `ixck [4.34.1|0.5.0]`).

## 1. Compile a Lean Environment to Ixon

Compile a Lean module (or file) with the certified Lean-to-Ixon compiler:

```sh
ix compile MyModule --out mymod.ixe
```

`mymod.ixe` is a canonical, content-addressed environment with role bindings and certificates attached.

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

*(Note: `ix check-lean` and `ix verify-host` remain available for one release as deprecated aliases printing a notice to stderr; prefer `ixck check` and `ixck verify-host`.)*

## 3. Prove a Single Constant on CPU

From a trusted self-compile, look up a constant's content address, persist a `Check` claim, prove it, and verify it:

```sh
ADDR=$(ix addr-of MyModule.myTheorem --ixe mymod.ixe)
CLAIM=$(ix claim check "$ADDR")
ix prove --claim "$CLAIM" --ixe mymod.ixe > proof.log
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
ix shard mymod.ixe --out mymod.ixes

# 2. Prove all shards and fold into one CheckEnv aggregate root
export AIUR_LANES_CACHE_DIR=$PWD/cache
ix prove --ixe mymod.ixe --ixes mymod.ixes --aggregate \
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

Shrink an aggregate `CheckEnv` (or `Catalog`) root into a compact transparent Protocol `v6` (or blinded `v6-zk`) STARK (`IXSTARK6` v3, 1–8 hops, zero trusted setup). `ix verify` verifies the outer proof with CertiFRI's strict compact Lean verifier (`OuterCompact.outerAcceptsStrict`):

```sh
# Transparent Protocol v6 outer proof
SHRUNK=$(ix compress --stark "$ROOT_PROOF")
ix verify "$SHRUNK"

# Blinded Protocol v6-zk outer proof. The Rust prover has no proved hiding guarantee.
SHRUNK_ZK=$(ix compress --stark-zk "$ROOT_PROOF")
ix verify "$SHRUNK_ZK"
```

For `1..=8`-hop `lean-tiling2-v1` `IXSTARK6` v3 proofs verified against a pinned outer verifying key, pass `--outer-vk`, `--outer-vk-digest`, `--outer-meta`, and `--outer-meta-digest`:

```sh
ix verify "$SHRUNK" \
  --outer-vk outer.vk --outer-vk-digest <64-hex-blake3> \
  --outer-meta outer.meta.json --outer-meta-digest <64-hex-blake3>
```

`ix compress --stark` and `--stark-zk` default to the `ULTRA_COMPACT_400KB_ZK` FRI profile (`q = 55, qpow = 30`) and 1-hop `compiled-trace-v1` (~5 MiB); pass `--balanced` for `COMPACT_400KB_BALANCED` (`q = 58, qpow = 28`), `IX_AIUR_SHRINK_FAST_POW=1` for `COMPACT_400KB_FAST` (`q = 62, qpow = 24`), and `--multihop` / `--tiling2-bundle <DIR>` for multi-hop `lean-tiling2-v1` (~400 KiB). Legacy pairing-based proofs (`--aiur-stages`, `--aiur-gl`, `--aiur-chain`) live under `ix legacy` and are refused by `ix verify` unless `--allow-legacy` is explicitly passed; see [legacy-pairing.md](legacy-pairing.md).

## 7. Amortized 257-Byte Margin Proofs (`ix margin`)

Once an aggregate `CheckEnv` proof commits to a curated table of up to **256 constants** (a sorted canonical Merkle tree of depth ≤ 8), any individual constant in the table can be proved included in **257 bytes** (`1`-byte leaf index + `8 × 32`-byte siblings, fitting inside Fermat's 262-byte margin budget) and verified in microseconds:

```sh
# 1. Export a curated table of up to 256 constants bound to a CheckEnv root
ix margin export --ixe mymod.ixe --consts-file famous256.txt \
  --proof "$ROOT_PROOF" --out margin256.json

# 2. Generate a compact 257-byte inclusion proof for one constant
ix margin prove --table margin256.json MyModule.myTheorem --out theorem.ixmp

# 3. Verify the backing CheckEnv proof and the inclusion against its root
ix margin verify --proof "$ROOT_PROOF" --table margin256.json \
  --const MyModule.myTheorem theorem.ixmp
```

`margin export --proof` compares the table root with the wrapper claim.
`margin verify --proof` checks the backing proof and its claim policy before
using that root. For repeated inclusions, pass an independently verified
root with `--root`. Checking only a root or a table leaves that root
unauthenticated by the command. Compare the leaf address with your trusted
compile. A name lookup in a supplied table cannot authenticate it.

If the reader holds only the root (and not the 32-byte leaf address), export up to **128 constants** (`--max 128`) and pass `--embed-leaf` to `ix margin prove` and `ix margin verify` (`1`-byte index + `32`-byte leaf + `7 × 32`-byte siblings = **257 bytes**).

To build a `Reveal` claim committing to specific fields of a committed constant (`$COMM_ADDR`), write a JSON file encoding `Ix.RevealConstantInfo` (tagged by `"variant"` in `{defn, recr, axio, quot, cPrj, rPrj, iPrj, dPrj, muts}`) and pass `--info` (optionally with `--binders "$BINDERS_ADDR"`):

```sh
printf '{"variant":"defn","typ":"%s"}\n' "$TYPE_ADDR" > reveal.json
ix claim reveal "$COMM_ADDR" --info reveal.json
```

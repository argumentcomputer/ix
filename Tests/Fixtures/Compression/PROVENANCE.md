# Compressed Nat.add_comm root, release 0.6

`nat-add-comm.ixon-proof` is a recursive KZG proof of `Nat.add_comm` + the
default 108-role table's aggregate root under the bundled 0.6 verifying keys
(Protocol `v6`, 128-bit `Fp^3` FRI, key-bound KZG transcripts `vk_version = 8`,
hardened formal IxVM / MultiStark verifier / aggregation circuits).
`lake test -- compression-release` checks that `ix verify` accepts it, and that it
refuses the same proof under another claim. Replace it whenever the release
changes (see "Deriving the verifying keys" in `crates/proof-compression/README.md`).

## Artifact identity

- Format: serialized `Ixon.Proof`, a `CheckEnv` claim with an `IXBN` recursive
  KZG packet (`vk_version = 8`, 1,909-byte packet)
- Ixon content address (BLAKE3):
  `f6e7fdb3e212cc36083e39243e7a7b9afd20421548e57e3fecd0150da219d6c1`
- SHA-256: `5ada96350c9f290eeda7269e05cd69fd88c85abd4eb2b59f45290de38861ec4a`
- Size: 2,020 bytes
- Claim digest (BLAKE3 of the claim):
  `7276777b46265570e99e572d223026bcab0647c82ed340b7790c6033433e7763`
- Environment canonical tree root:
  `0d55f4d5dafcccafde3f78636a68e1209f347d8782f00f3c72568af6ca7b54d1`
- Role table: `c60dd3126e86fe6d5221f514a229569a30d1c1075f88f3b23243df82da8194b7`
  (the default role table; not assumed by the root claim — validated lazily by
  the leaf proofs under it as far as each check uses the table, or discharged by
  a binding proof verified during aggregation)
- Root layout: `verifying-keys/0.6/root-layout.ixl` (96 bytes, BLAKE3
  `baf7e4f0f7dd873a0e72dd3cd600732e0ae68c4c28fa5e1bb6c7b7588ad7aca0`,
  `--headroom 1`)
- Recursive verifying key: `verifying-keys/0.6/recursive-vk.bin`, BLAKE3
  `3ba4f8a4a88d427c82c5146a3e712bf49f70434955e4b364627c3e12d475adcb`
  (ID `7182cd465935d85032f40e689915064a020f294e81ff9c243267a5d9719f28ef`),
  under the released Aztec Ignition setup

## Inputs and producer

- Environment: `Nat.add_comm` together with the 108 default-table roles
  (`IxCK/Kernel/Key.lean`), compiled into `nat-default-roles.ixe`
  (5,625 constants)
- Aggregate root:
  `936b7f95176dfee4d992bab9c1544b30a6e433125694370e34d1d9f349354819`
  (`ix verify --aggregate` PASS with zero `--allow-*` flags)
- Backends: Protocol `v6` (`Fp^3`, `Parameters::DEFAULT`: `lb=2, q=128, qpow=20`),
  formal IxVM artifact `5d099cad…` (key `49069013…`) and formal aggregation key
  BLAKE3 `e28ef326f80704567ddd29fd1367f21318335626c1b692b9588ee3ae7605175d`
  (artifact `7234e606…`)
- Host: CPU build (24 Rayon threads, 495 GiB RAM, warm fixed-preprocessing
  cache):
  - Normalize (`--headroom 1`): 41.7 s prove (1 trace shard, 2,097,152 rows)
  - Stage-0 FRI: 425.1 s prove+verify, 350.3 GiB peak RSS, 1,908,501-byte FRI
    proof
  - Stage-1 KZG (warm fixed cache): 1,294.8 s wall, 87.6 GiB peak RSS,
    27,333-byte proof (9.06 ms verify)
  - Stage-2 Recursive KZG (warm fixed cache): 473.9 s wall, 60.3 GiB peak RSS,
    1,909-byte packet (3.74 ms native verify)

## BLS12-381 release regression

To reproduce the raw input from source, run the following at the repository root.
The input test compiles `Nat.add_comm` and the 108 role names, generates two
shards, and compares the resulting aggregate claim byte-for-byte with the claim
in the release fixture. The shard count affects the root. With this partition, the manifest verifier
accounts for 5,759 claimable constants. It separately reports 48 unsafe or
partial constants and six using inert axioms. Its acceptance is a runtime
aggregate check. The single-run IxVM theorem does not cover the aggregate
root or partition composition.

```sh
lake build ix
lake exe IxManualTests bls-release-input
work=.lake/bls-release-input
.lake/build/bin/ix prove --aggregate --ixe "$work/nat.ixe" --ixes "$work/nat2.ixes" --report "$work/root.json"
```

A CPU run at `fea122372` regenerated the two leaf proofs and their join.
The CPU run returned the 60-trace-shard join after its attempt to reduce
the root to one trace shard did not fit the lane plan. The raw proof is
103,078,150 bytes and has address
`edaf4767bad746ca41b3f9d77f4c3825845e29511c1d3d191dfcf52b09e1d41a`.
A separate invocation of `ix verify --aggregate --ixe ... --ixes ...`
accepted it against the regenerated partition with the claim digest and tree
root recorded above. This recovers the historical statement. The original
raw proof's bytes are identified separately by `936b7f95…`.

A subsequent CPU run wrapped the regenerated aggregate from 60 trace shards to
12, then 3, then 1. Independent aggregate verification accepted the one-shard
root `a5d6764c4ad813ac996b5487412f3d4abf6d2ec2368f7fbafd8907c3a5cab176`
against the same manifest and claim. The following commands reproduce the steps
with the host workspace and RAM budgets used for that run. Use the address
returned by the local prover, since regenerated proof bytes can differ.

```sh
work=.lake/bls-release-input
ix=.lake/build/bin/ix
export IX_AIUR_ARTIFACT_DIGEST=5d099cadc8e74f2d687e99ef97d28eaa2a69ec2de2600c34a2c121e6d787c43e
export IX_AGGR_ARTIFACT_DIGEST=7234e606a5985bf0963186fa0043ecbc3e08ddfadebbe722769653e052d19d72
export AIUR_HOST_WORKSPACE_BYTES=137438953472
raw=$(jq -er 'select(.verified) | .root' "$work/root.json")
"$ix" aggregate --ixe "$work/nat.ixe" --ixes "$work/nat2.ixes" --jobs 1 --max-ram 384 --wrap-root "$raw" > "$work/wrap.log"
wrapped=$(tail -n 1 "$work/wrap.log")
"$ix" verify --aggregate --ixe "$work/nat.ixe" --ixes "$work/nat2.ixes" "$wrapped"
"$ix" compress normalize --max-ram 384 "$wrapped" "$work/normalized-release"
```

Normalization produced a 7,912,534-byte root proof with BLAKE3
`bb74ffa68a44f79e8ac2ccc14b26a945a424ab96a50f06bb33495640fd4ebbca`.
The fixed layout matched the published layout byte-for-byte. A separate
`stark-verifier wrap-input` run verified the proof and root claims against the
release root key pin `e28ef326f80704567ddd29fd1367f21318335626c1b692b9588ee3ae7605175d`.
This is the input to stage-0 FRI. Exporting the wrapper with
`stark-export export-trace`, `--compress-wrap` and the checked-in
`m16384w64.policy.json` produced package BLAKE3
`c6adddbe5898e02ceae963d30031a4da10580a9c3d2f37476eb663ca71055b23`.
The checked-in v5 layout requires `ebd592989221b4173017dd4756f9614d116b6354615f08c0451f039a10c5837a`.
The current package's bytecode accepted the normalized root. Running
`stark-verifier test` with that package and the invocation written by
`wrap-input` also checked rejection of changed public inputs, truncated
streams, altered proof openings and an altered key. The v5 layout still
refuses this package at its artifact pin.

Rebuilding `stark-export` from `c8065b1d5` and using that revision's grouping
policy reproduced the v5 package byte-for-byte by digest (3,328,114 bytes).
Its bytecode rejected this normalized release root during
`SystemDeserialize::read_sys_circuits_n`. The historical source defines
`ExtGoldilocks` with two coefficients. Release 0.6 uses three.

For a separate FRI experiment, `stark-verifier wrap-plan` derived a layout
for the current package and this normalized root. `wrap-prove` produced a
one-shard, 8,390,605-byte FRI proof under that layout. An independent
`wrap-verify` accepted it against the expected root key and claims, and
rejected it when the expected root key digest changed by one bit.

| BLAKE3 identity | Value |
| --- | --- |
| Current wrapper package | `c6adddbe5898e02ceae963d30031a4da10580a9c3d2f37476eb663ca71055b23` |
| Layout derived by `wrap-plan` | `4d8aa524077d984201af50d536f37a5b0b9f0703da096243ba769d5d79b2e579` |
| Wrapper verification key | `15f0d381096765da2f03c32e519b9bd736c9abb707380ef8cb05060af6042958` |
| FRI proof produced in this run | `1d80230de35a3354de67c4a42b88093114d03387713d31966141378959302c8b` |

The layout and wrapper key above identify this run of the Rust lowering.
Reproduction under a reviewed BLS stage manifest and through the final
Filecoin verifier remains open.

The BLS test reads the verified root address from `$IX_BLS_WORK/root.json`
(default `.lake/bls-release-input/root.json`). The claim digest
above also identifies regenerated proofs whose proof bytes differ. To run the
L3 test use `lake exe IxManualTests bls-release-compression` with
`IX_BLS_STAGES` and `IX_BLS_VERIFIER` pointing to the stage manifest and
verifier bundle, and `IX_BLS_STAGES_BLAKE3` and `IX_BLS_VERIFIER_BLAKE3`
set to their independently reviewed pins. If the report is absent, the test
looks up the historical raw aggregate in the local store. Set `IX_BLS_ROOT` to a serialized raw aggregate
file or store address to test a regenerated proof of the same claim.
It checks the claim digest before proving, verifies the aggregate, invokes
`ix compress` into a fresh directory and verifies its output in a second
store under the Filecoin setup. It also checks rejection of a changed claim
and an incorrect bundle pin, and requires compression to reject the same
aggregate claim with its proof payload removed. The independent verifier pin
must identify a key reviewed against the compiled narrow-proof verifier circuit.
The regression exercises that key on concrete inputs.

Legacy final PLONK and Groth16 compression stages are retired in favor of the
pure-Rust `aiur_backend::plonk::native` and `aiur_backend::groth16` backends;
archived release 0.5 PLONK and development Groth16 verifying keys remain under
`verifying-keys/0.5/` for `#[cfg(test)]` verification coverage only.

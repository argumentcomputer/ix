# ix PLONK Solidity adapter

`IxPlonkVerifier` binds a caller-supplied expected claim digest to two
little-endian 128-bit public inputs and calls a fixed PLONK verifier address
pinned by its `codehash`. `IxL3PlonkVerifier` additionally computes the
aggregate claim digest from `(claim_bytes, proof_key_digest)` in-contract via
BLAKE3 before delegating to the pinned PLONK verifier. BLS12-381 uses Pectra
EIP-2537 precompiles (`0x0c`, `0x0f`).

> **Legacy demonstration status (NOT supported in production):** The BLS12-381
> pairing endpoint (`EP2`) is a legacy academic demonstration grouped under
> `ix legacy` and refused by `ix verify`
> ([docs/legacy-pairing.md](../../docs/legacy-pairing.md)). Classical security
> is capped at **~113.4 bits** for BLS12-381 (Cheon's attack on Filecoin's
> `challenge_19` `2^28` powers-of-tau setup — **not** 126–128 bits), with
> **0 bits post-quantum** (Shor's algorithm). Legacy BN254 (`EP3`) verifiers,
> tests, and fixtures (`PlonkVerifier.sol`, `IxPlonkVerifier.t.sol`,
> `nat-add-comm.json`) were removed in Ix 0.6.0 due to BN254 pairing-curve
> security margins (~100 bits exTNFS). Production Ix proofs use transparent
> Endpoint 1 STARKs (`ix compress --mode stark` / `--mode stark-zk`).

## Deployment & verification

Deploy a Pectra EIP-2537 BLS12-381 PLONK verifier (`Bls12381PlonkVerifier.sol`)
and pass its address and `codehash` to the adapter constructor
(`IxPlonkVerifier` or `IxL3PlonkVerifier`). Applications must select the
intended adapter and derive the expected digest independently of the proof.
Proofs use the gnark-compatible `MarshalSolidity` encoding (`proof.solidity.bin`);
native (`IXNPPR01`) and envelope encodings are rejected. A successful `verify`
call returns `true`.

Development trapdoor SRS setups (`Bls12381PlonkVerifier.DEV_INSECURE.sol`) emit
a renamed contract (`PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY`) and must never
be deployed.

## Foundry tests

The BLS12-381 tests use `testdata/bls12-381/Bls12381PlonkVerifier.sol` and
`testdata/bls12-381/proof.json` (plus `testdata/bls12-381-terminal/` and the
generic `IxL3PlonkVerifier` adapter tests). The test suites cover acceptance,
changed digests, malformed proofs, raw-verifier negative controls (unreduced
inputs `input + R_MOD`, all-zero proofs, and BLS12-381 non-subgroup torsion
points), gas griefing, and deployment-size limits:

```sh
forge test --root contracts/plonk -vv
```

The pinned test configuration uses solc 0.8.37, via-IR, 200 optimizer runs,
Prague bytecode and Osaka execution rules. Keep deployment, external-call gas
and total transaction gas separate in benchmark results.

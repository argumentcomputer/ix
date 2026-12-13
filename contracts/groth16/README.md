# Legacy Groth16 adapters

These Solidity examples are retired. Do not deploy them in production. Ix
ships no production Groth16 setup or verifying key. The archived development
setup provides no security against someone who knows its setup secrets.

| Adapter | Pairing | Approximate classical ceiling | Post-quantum security |
| --- | --- | --- | --- |
| `IxGroth16Verifier` | BN254 | 100 bits | 0 bits |
| `IxBls12381Groth16Verifier` | BLS12-381 | 113 bits | 0 bits |

Each adapter pins an external verifier address and code hash. The deployer
must authenticate the circuit, setup, key and verifier code independently.
The BLS12-381 adapter requires the EIP-2537 precompiles. See the
[legacy pairing notes](../../docs/legacy-pairing.md) for the assumptions
behind these estimates.

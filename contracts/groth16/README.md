# Legacy BLS12-381 Groth16 adapter

This Solidity example is retired. Do not deploy it in production. Ix ships no
production Groth16 setup or verifying key. The archived development setup
provides no security against someone who knows its setup secrets. Legacy BN254
(`EP3`) Groth16 adapters and fixtures were removed in Ix 0.6.0.

| Adapter | Pairing | Approximate classical ceiling | Post-quantum security |
| --- | --- | --- | --- |
| `IxBls12381Groth16Verifier` | BLS12-381 | 113 bits | 0 bits |

The adapter pins an external verifier address and code hash. The deployer must
authenticate the circuit, setup, key and verifier code independently. The
BLS12-381 adapter requires the EIP-2537 precompiles. See the
[legacy pairing notes](../../docs/legacy-pairing.md) for the assumptions behind
these estimates.

// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.28;

interface IGroth16Verifier {
    function verifyProof(bytes calldata proof, uint256[2] calldata publicInputs) external view;
}

/// @notice Legacy demonstration only. Do not deploy in production.
/// Classical security is capped at about 113 bits for BLS12-381.
/// These pairing proofs offer zero bits of post-quantum security.
/// @dev EIP-2537 BLS12-381 Groth16 adapter. The verifier address and code hash fix
/// the circuit, setup and aggregation program.
contract IxBls12381Groth16Verifier {
    // Malformed pairing inputs can consume all gas forwarded to a precompile.
    uint256 public constant VERIFICATION_GAS = 1_000_000;
    IGroth16Verifier public immutable verifier;
    bytes32 public immutable verifierCodeHash;

    constructor(IGroth16Verifier trustedVerifier, bytes32 trustedCodeHash) {
        require(address(trustedVerifier).code.length != 0, "missing verifier code");
        require(address(trustedVerifier).codehash == trustedCodeHash, "verifier code differs");
        verifier = trustedVerifier;
        verifierCodeHash = trustedCodeHash;
    }

    /// The caller derives expectedClaimDigest independently of the proof.
    /// Accepts uncompressed BLS12-381 Groth16 proofs: 384 bytes (plain) or
    /// 576 bytes (one Pedersen commitment + commitment Pok).
    function verify(bytes calldata proof, bytes32 expectedClaimDigest) external view returns (bool) {
        if (proof.length != 384 && proof.length != 576) return false;
        if (address(verifier).codehash != verifierCodeHash) return false;
        uint256[2] memory publicInputs = [
            uint256(_reverse128(uint128(uint256(expectedClaimDigest) >> 128))),
            uint256(_reverse128(uint128(uint256(expectedClaimDigest))))
        ];
        // EIP-150 forwards at most 63/64 of remaining gas; require enough caller gas
        // for the full VERIFICATION_GAS stipend so gas starvation reverts instead of
        // returning false on a valid proof via catch.
        require(gasleft() >= (VERIFICATION_GAS * 64) / 63 + 10_000, "insufficient gas");
        try verifier.verifyProof{gas: VERIFICATION_GAS}(proof, publicInputs) {
            return true;
        } catch {
            return false;
        }
    }

    function _reverse128(uint128 value) private pure returns (uint128) {
        value = ((value >> 8) & 0x00ff00ff00ff00ff00ff00ff00ff00ff) |
            ((value & 0x00ff00ff00ff00ff00ff00ff00ff00ff) << 8);
        value = ((value >> 16) & 0x0000ffff0000ffff0000ffff0000ffff) |
            ((value & 0x0000ffff0000ffff0000ffff0000ffff) << 16);
        value = ((value >> 32) & 0x00000000ffffffff00000000ffffffff) |
            ((value & 0x00000000ffffffff00000000ffffffff) << 32);
        return (value >> 64) | (value << 64);
    }
}

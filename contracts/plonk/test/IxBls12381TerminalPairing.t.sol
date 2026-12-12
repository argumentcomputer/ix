// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.28;

import {IxPlonkVerifier, IPlonkVerifier} from "../src/IxPlonkVerifier.sol";
import {PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY as Bls12381TerminalVerifier} from "../testdata/bls12-381-terminal/Bls12381PlonkVerifier.DEV_INSECURE.sol";

interface Vm {
    function projectRoot() external view returns (string memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
}

/// @notice End-to-end Prague EIP-2537 on-chain verification test for the real 381-bit
/// BLS12-381 terminal pairing PLONK proof (`domain = 2^21`, `2,060,096` wires, `1,777,510`
/// gates, Filecoin `challenge_19` G2 anchors `[G2, tau_F * G2]`, bound to `nat-add-comm`).
///
/// DEV SRS ONLY: the fixture verifier `PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY` is generated
/// from `Srs::unsafe_dev_setup` (local deterministic test SRS, NOT the 72 GiB Filecoin
/// `challenge_19` ceremony file). Do NOT deploy this verifier.
contract IxBls12381TerminalPairingTest {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IxPlonkVerifier private adapter;
    Bls12381TerminalVerifier private plonk;
    bytes private proof;
    bytes32 private digest;
    uint256 private domain;
    uint256 private wires;
    uint256 private gates;

    event log_named_uint(string key, uint256 value);

    function setUp() public {
        string memory fixture = vm.readFile(
            string.concat(vm.projectRoot(), "/testdata/bls12-381-terminal/proof.json")
        );
        require(
            keccak256(bytes(vm.parseJsonString(fixture, ".curve"))) == keccak256(bytes("bls12-381")),
            "fixture is not BLS12-381"
        );
        require(
            vm.parseJsonBytes32(fixture, ".rootClaimDigest") ==
                bytes32(0x7276777b46265570e99e572d223026bcab0647c82ed340b7790c6033433e7763),
            "unexpected nat-add-comm root claim digest"
        );
        proof = vm.parseJsonBytes(fixture, ".proof");
        digest = vm.parseJsonBytes32(fixture, ".claimDigest");
        domain = vm.parseJsonUint(fixture, ".domain");
        wires = vm.parseJsonUint(fixture, ".wires");
        gates = vm.parseJsonUint(fixture, ".gates");
        require(domain == (1 << 21), "expected 2^21 PLONK domain");
        plonk = new Bls12381TerminalVerifier();
        adapter = new IxPlonkVerifier(IPlonkVerifier(address(plonk)), address(plonk).codehash);
    }

    function testRealBls12381TerminalPairingProofEip2537() public {
        bytes memory bytes_ = proof;
        require(bytes_.length == 1184, "unexpected BLS12-381 PLONK Solidity proof length");

        uint256[] memory rawInputs = _digestToInputs(digest);
        uint256 rawStart = gasleft();
        require(plonk.Verify{gas: 2_000_000}(bytes_, rawInputs), "raw EIP-2537 verifier rejected real terminal proof");
        uint256 rawUsed = rawStart - gasleft();

        uint256 start = gasleft();
        require(adapter.verify{gas: 2_000_000}(bytes_, digest), "IxPlonkVerifier rejected real 381-bit BLS12-381 terminal proof");
        uint256 used = start - gasleft();

        emit log_named_uint("Real 381-bit BLS12-381 terminal PLONK domain", domain);
        emit log_named_uint("Real 381-bit BLS12-381 terminal SCS wires", wires);
        emit log_named_uint("Real 381-bit BLS12-381 terminal PLONK gates", gates);
        emit log_named_uint("Real 381-bit BLS12-381 raw EIP-2537 Verify gas", rawUsed);
        emit log_named_uint("Real 381-bit BLS12-381 IxPlonkVerifier external call gas", used);
        emit log_named_uint("Real 381-bit BLS12-381 PLONK proof bytes", bytes_.length);
        emit log_named_uint("Real 381-bit BLS12-381 ABI calldata bytes", abi.encodeCall(adapter.verify, (bytes_, digest)).length);
        require(used < adapter.VERIFICATION_GAS(), "verification exceeds adapter gas budget");
    }

    function testRealBls12381TerminalBothDigestHalvesBound() public view {
        _reject(proof, digest ^ bytes32(uint256(1)));
        _reject(proof, digest ^ bytes32(uint256(1) << 128));
    }

    function testRealBls12381TerminalTamperAndTorsionRejected() public view {
        uint256 BLS12_381_R_MOD = 52435875175126190479447740508185965837690552500527637822603658699938581184513;
        uint256[] memory validInputs = _digestToInputs(digest);

        // Wrong length and flipped byte.
        _reject(new bytes(proof.length - 1), digest);
        _reject(bytes.concat(proof, hex"00"), digest);
        bytes memory wrong = proof;
        wrong[0] ^= bytes1(0x01);
        _reject(wrong, digest);

        // All-zero proof.
        bytes memory allZero = new bytes(proof.length);
        _assertRawRejected(allZero, validInputs, "raw verifier accepted all-zero proof");
        _reject(allZero, digest);

        // Unreduced public inputs (`input + R_MOD` and exact `R_MOD`) must revert on raw verifier.
        uint256[] memory bad0 = new uint256[](2);
        bad0[0] = validInputs[0] + BLS12_381_R_MOD;
        bad0[1] = validInputs[1];
        _assertRawReverts(proof, bad0, "raw verifier accepted input[0] + R_MOD");

        uint256[] memory exactR = new uint256[](2);
        exactR[0] = BLS12_381_R_MOD;
        exactR[1] = validInputs[1];
        _assertRawReverts(proof, exactR, "raw verifier accepted input[0] == R_MOD");

        // BLS12-381 on-curve non-subgroup 3-torsion point `(0, 2)` in L, Z, W_zeta, BSB22 slots.
        uint256[4] memory g1Offsets = [uint256(0x00), uint256(0x2e0), uint256(0x360), uint256(0x440)];
        for (uint256 i; i < g1Offsets.length; ++i) {
            bytes memory torsionProof = _withBlsTorsionG1(proof, g1Offsets[i]);
            _assertRawRejected(torsionProof, validInputs, "raw verifier accepted torsion point (0, 2)");
            _reject(torsionProof, digest);
        }
    }

    function testRealBls12381TerminalDeploymentLimits() public view {
        require(address(plonk).code.length <= 24576, "BLS12-381 terminal verifier exceeds EIP-170");
        require(address(adapter).code.length <= 24576, "adapter exceeds EIP-170");
        require(
            type(Bls12381TerminalVerifier).creationCode.length <= 49152,
            "BLS12-381 terminal verifier initcode exceeds EIP-3860"
        );
    }

    function _withBlsTorsionG1(bytes memory base, uint256 offset) private pure returns (bytes memory mutated) {
        mutated = bytes.concat(base);
        for (uint256 i; i < 96; ++i) {
            mutated[offset + i] = bytes1(0x00);
        }
        mutated[offset + 95] = bytes1(0x02);
    }

    function _digestToInputs(bytes32 expectedClaimDigest) private pure returns (uint256[] memory inputs) {
        inputs = new uint256[](2);
        inputs[0] = _reverse128(uint128(uint256(expectedClaimDigest) >> 128));
        inputs[1] = _reverse128(uint128(uint256(expectedClaimDigest)));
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

    function _assertRawReverts(bytes memory p, uint256[] memory inputs, string memory errMsg) private view {
        try plonk.Verify{gas: 2_000_000}(p, inputs) returns (bool) {
            revert(errMsg);
        } catch {}
    }

    function _assertRawRejected(bytes memory p, uint256[] memory inputs, string memory errMsg) private view {
        try plonk.Verify{gas: 2_000_000}(p, inputs) returns (bool valid) {
            require(!valid, errMsg);
        } catch {}
    }

    function _reject(bytes memory badProof, bytes32 badDigest) private view {
        require(!adapter.verify{gas: 2_000_000}(badProof, badDigest), "invalid BLS12-381 terminal proof accepted");
    }
}

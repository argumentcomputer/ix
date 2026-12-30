// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.28;

import {IxL3PlonkVerifier} from "../src/IxL3PlonkVerifier.sol";
import {IPlonkVerifier} from "../src/IxPlonkVerifier.sol";

interface Vm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
}

/// Deterministic mock terminal PLONK verifier that accepts registered
/// `(proof, stmtLow, stmtHigh)` tuples, modeling a real terminal circuit that
/// validates any well-formed two-limb statement regardless of which inner STARK
/// key produced it.
contract MockL3PlonkVerifier is IPlonkVerifier {
    mapping(bytes32 => bool) public accepted;

    function accept(bytes calldata proof, uint256 stmtLow, uint256 stmtHigh) external {
        accepted[keccak256(abi.encode(proof, stmtLow, stmtHigh))] = true;
    }

    function Verify(bytes calldata proof, uint256[] calldata publicInputs) external view returns (bool) {
        if (publicInputs.length != 2) return false;
        return accepted[keccak256(abi.encode(proof, publicInputs[0], publicInputs[1]))];
    }
}

contract GasGriefL3PlonkVerifier is IPlonkVerifier {
    function Verify(bytes calldata, uint256[] calldata) external pure returns (bool) {
        uint256 i;
        while (true) {
            unchecked {
                ++i;
            }
        }
        return i == 0;
    }
}

contract IxL3PlonkVerifierTest {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    // Shared test vector pinned identically in Rust (`l3_verifier::tests::deterministic_solidity_parity_vector`).
    bytes32 private constant ROOT_VK_BLAKE3 =
        0xd3813ae554af0aa6a24c5c72c796e17403756aa1f9cabbb08519ed4d767c9f13;
    bytes32 private constant WRAP_KEY_BLAKE3 =
        0x1bc0cd05e3d1ad8d0102030405060708090a0b0c0d0e0f101112131415161718;
    bytes32 private constant WRAP_LAYOUT_BLAKE3 =
        0x81b62471a48b5ec8000000000000000000000000000000000000000000000001;
    bytes32 private constant CLAIM_DIGEST =
        0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef;

    // Expected 2-layer terminal statement and LE 128-bit limbs (cross-checked against Rust blake3).
    bytes32 private constant EXPECTED_TERMINAL_STATEMENT =
        0x4ff9237e250652a41232734d32290ff46ccc00f54cccafeb52cf50c6f985da51;
    uint256 private constant EXPECTED_STMT_LOW = 0xf40f29324d733212a45206257e23f94f;
    uint256 private constant EXPECTED_STMT_HIGH = 0x51da85f9c650cf52ebafcc4cf500cc6c;

    MockL3PlonkVerifier private plonk;
    IxL3PlonkVerifier private adapter;
    bytes private honestProof;

    event log_named_uint(string key, uint256 value);
    event log_named_bytes32(string key, bytes32 value);

    function _release05Prefix() private pure returns (uint64[10] memory p) {
        p[0] = 1;
        p[1] = 0;
        p[2] = 2736370005;
        p[3] = 1983549104;
        p[4] = 896032380;
        p[5] = 1564468090;
        p[6] = 1137178757;
        p[7] = 4223943773;
        p[8] = 1723211272;
        p[9] = 3024343524;
    }

    function _defaultConfig(IPlonkVerifier v) private view returns (IxL3PlonkVerifier.Config memory) {
        return IxL3PlonkVerifier.Config({
            verifier: v,
            verifierCodeHash: address(v).codehash,
            rootVkBlake3: ROOT_VK_BLAKE3,
            rootStatementPrefix: _release05Prefix(),
            wrapKeyBlake3: WRAP_KEY_BLAKE3,
            wrapClaimPrefix: [uint64(1), uint64(0)],
            wrapLayoutBlake3: WRAP_LAYOUT_BLAKE3
        });
    }

    function setUp() public {
        plonk = new MockL3PlonkVerifier();
        adapter = new IxL3PlonkVerifier(_defaultConfig(IPlonkVerifier(address(plonk))));
        honestProof = hex"deadbeef0102030405060708090a0b0c";
        (uint256 low, uint256 high) = adapter.derivePublicInputs(CLAIM_DIGEST);
        plonk.accept(honestProof, low, high);
    }

    function testExactTwoLayerStatementMatchesRustVector() public {
        uint256 start = gasleft();
        bytes32 stmt = adapter.deriveTerminalStatement(CLAIM_DIGEST);
        (uint256 low, uint256 high) = adapter.derivePublicInputs(CLAIM_DIGEST);
        uint256 deriveGas = start - gasleft();
        emit log_named_bytes32("terminal_statement", stmt);
        emit log_named_uint("stmt_low", low);
        emit log_named_uint("stmt_high", high);
        emit log_named_uint("derive_gas", deriveGas);
        require(stmt == EXPECTED_TERMINAL_STATEMENT, "terminal statement mismatch");
        require(low == EXPECTED_STMT_LOW, "stmtLow mismatch");
        require(high == EXPECTED_STMT_HIGH, "stmtHigh mismatch");
        // Verify getter round-trip on immutable rootStatementPrefix.
        uint64[10] memory gotPrefix = adapter.rootStatementPrefix();
        uint64[10] memory wantPrefix = _release05Prefix();
        for (uint256 i; i < 10; ++i) {
            require(gotPrefix[i] == wantPrefix[i], "rootStatementPrefix mismatch");
        }
    }

    function testPositiveVerificationAcceptsHonestProof() public {
        uint256 start = gasleft();
        require(adapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST), "valid L3 proof rejected");
        uint256 used = start - gasleft();
        emit log_named_uint("verify_gas_with_mock_plonk", used);
        require(used < adapter.VERIFICATION_GAS(), "verification exceeds gas stipend");
    }

    function testNegativeControlWrongClaimDigestRejected() public view {
        require(!adapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST ^ bytes32(uint256(1))), "flipped low bit accepted");
        require(
            !adapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST ^ bytes32(uint256(1) << 128)),
            "flipped high bit accepted"
        );
        require(!adapter.verify{gas: 2_000_000}(honestProof, bytes32(0)), "zero claim digest accepted");
    }

    /// Critical negative control: a valid terminal PLONK proof under the SAME
    /// underlying PLONK verifier for a non-IxVM wrapper STARK key K* MUST be rejected.
    function testNegativeControlForeignWrapperKeyKStarRejected() public {
        IxL3PlonkVerifier.Config memory rogueCfg = _defaultConfig(IPlonkVerifier(address(plonk)));
        rogueCfg.wrapKeyBlake3 = bytes32(uint256(0xDEADBEEF));
        IxL3PlonkVerifier rogueAdapter = new IxL3PlonkVerifier(rogueCfg);

        bytes memory rogueProof = hex"cafe000102030405060708090a0b0c0d";
        (uint256 rogueLow, uint256 rogueHigh) = rogueAdapter.derivePublicInputs(CLAIM_DIGEST);
        plonk.accept(rogueProof, rogueLow, rogueHigh);

        // Underlying PLONK verifier and rogue adapter accept rogueProof on S*...
        require(rogueAdapter.verify{gas: 2_000_000}(rogueProof, CLAIM_DIGEST), "sanity: rogue adapter accepts");
        // ...but the honest IxL3PlonkVerifier MUST reject it!
        require(
            !adapter.verify{gas: 2_000_000}(rogueProof, CLAIM_DIGEST),
            "valid L3 proof for foreign wrapper key K* was accepted"
        );
    }

    /// Critical negative control: a valid terminal PLONK proof under the SAME
    /// underlying PLONK verifier for a non-IxVM root STARK key K_root* MUST be rejected.
    function testNegativeControlForeignRootKeyKRootStarRejected() public {
        IxL3PlonkVerifier.Config memory rogueCfg = _defaultConfig(IPlonkVerifier(address(plonk)));
        rogueCfg.rootVkBlake3 = bytes32(uint256(0xBAD0C0DE));
        IxL3PlonkVerifier rogueAdapter = new IxL3PlonkVerifier(rogueCfg);

        bytes memory rogueProof = hex"feed000102030405060708090a0b0c0d";
        (uint256 rogueLow, uint256 rogueHigh) = rogueAdapter.derivePublicInputs(CLAIM_DIGEST);
        plonk.accept(rogueProof, rogueLow, rogueHigh);

        require(rogueAdapter.verify{gas: 2_000_000}(rogueProof, CLAIM_DIGEST), "sanity: rogue root adapter accepts");
        require(
            !adapter.verify{gas: 2_000_000}(rogueProof, CLAIM_DIGEST),
            "valid L3 proof for foreign root key K_root* was accepted"
        );
    }

    /// Negative control: different root or wrapper claim prefixes under the same
    /// underlying PLONK verifier MUST be rejected.
    function testNegativeControlForeignPrefixesRejected() public {
        // Swapped root statement prefix.
        IxL3PlonkVerifier.Config memory altRoot = _defaultConfig(IPlonkVerifier(address(plonk)));
        altRoot.rootStatementPrefix[1] = 1;
        IxL3PlonkVerifier altRootAdapter = new IxL3PlonkVerifier(altRoot);
        bytes memory p1 = hex"aa01";
        (uint256 l1, uint256 h1) = altRootAdapter.derivePublicInputs(CLAIM_DIGEST);
        plonk.accept(p1, l1, h1);
        require(!adapter.verify{gas: 2_000_000}(p1, CLAIM_DIGEST), "swapped root prefix accepted");

        // Swapped wrap claim prefix.
        IxL3PlonkVerifier.Config memory altWrap = _defaultConfig(IPlonkVerifier(address(plonk)));
        altWrap.wrapClaimPrefix[1] = 7;
        IxL3PlonkVerifier altWrapAdapter = new IxL3PlonkVerifier(altWrap);
        bytes memory p2 = hex"bb02";
        (uint256 l2, uint256 h2) = altWrapAdapter.derivePublicInputs(CLAIM_DIGEST);
        plonk.accept(p2, l2, h2);
        require(!adapter.verify{gas: 2_000_000}(p2, CLAIM_DIGEST), "swapped wrap prefix accepted");
    }

    function testConstructorValidationAndWrongCodehashRejected() public {
        // Missing verifier code.
        IxL3PlonkVerifier.Config memory c1 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c1.verifier = IPlonkVerifier(address(1));
        c1.verifierCodeHash = bytes32(0);
        try new IxL3PlonkVerifier(c1) {
            revert("missing verifier code accepted");
        } catch {}

        // Mismatched verifier code hash.
        IxL3PlonkVerifier.Config memory c2 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c2.verifierCodeHash = bytes32(uint256(1));
        try new IxL3PlonkVerifier(c2) {
            revert("wrong verifier codehash accepted");
        } catch {}

        // Zero rootVkBlake3, wrapKeyBlake3, or wrapLayoutBlake3.
        IxL3PlonkVerifier.Config memory c3 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c3.rootVkBlake3 = bytes32(0);
        try new IxL3PlonkVerifier(c3) {
            revert("zero rootVkBlake3 accepted");
        } catch {}

        IxL3PlonkVerifier.Config memory c4 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c4.wrapKeyBlake3 = bytes32(0);
        try new IxL3PlonkVerifier(c4) {
            revert("zero wrapKeyBlake3 accepted");
        } catch {}

        IxL3PlonkVerifier.Config memory c5 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c5.wrapLayoutBlake3 = bytes32(0);
        try new IxL3PlonkVerifier(c5) {
            revert("zero wrapLayoutBlake3 accepted");
        } catch {}

        // Non-canonical Goldilocks prefix words.
        IxL3PlonkVerifier.Config memory c6 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c6.rootStatementPrefix[9] = adapter.GOLDILOCKS_MODULUS();
        try new IxL3PlonkVerifier(c6) {
            revert("noncanonical rootStatementPrefix accepted");
        } catch {}

        IxL3PlonkVerifier.Config memory c7 = _defaultConfig(IPlonkVerifier(address(plonk)));
        c7.wrapClaimPrefix[0] = adapter.GOLDILOCKS_MODULUS();
        try new IxL3PlonkVerifier(c7) {
            revert("noncanonical wrapClaimPrefix accepted");
        } catch {}

        // Runtime codehash mutation at verifier address must fail closed.
        MockL3PlonkVerifier mutablePlonk = new MockL3PlonkVerifier();
        IxL3PlonkVerifier checkedAdapter =
            new IxL3PlonkVerifier(_defaultConfig(IPlonkVerifier(address(mutablePlonk))));
        (uint256 low, uint256 high) = checkedAdapter.derivePublicInputs(CLAIM_DIGEST);
        mutablePlonk.accept(honestProof, low, high);
        require(checkedAdapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST), "sanity: passes before etch");
        vm.etch(address(mutablePlonk), hex"600160005260206000f3");
        require(!checkedAdapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST), "mutated verifier code accepted");
    }

    function testGasGriefingBounded() public {
        GasGriefL3PlonkVerifier grief = new GasGriefL3PlonkVerifier();
        IxL3PlonkVerifier griefAdapter = new IxL3PlonkVerifier(_defaultConfig(IPlonkVerifier(address(grief))));
        uint256 start = gasleft();
        require(!griefAdapter.verify{gas: 2_000_000}(honestProof, CLAIM_DIGEST), "griefing verifier accepted");
        uint256 used = start - gasleft();
        require(used < 1_500_000, "griefing verifier exhausted caller gas");
    }

    function testInsufficientGasRevertsOnValidProof() public view {
        uint256 threshold = (adapter.VERIFICATION_GAS() * 64) / 63 + 10_000;
        // Include enough gas for derivePublicInputs (~150k) but still below the EIP-150 threshold.
        uint256[3] memory lowBudgets = [uint256(500_000), adapter.VERIFICATION_GAS(), threshold - 1];
        for (uint256 i; i < lowBudgets.length; ++i) {
            try adapter.verify{gas: lowBudgets[i]}(honestProof, CLAIM_DIGEST) returns (bool) {
                revert("low-gas verify returned instead of reverting");
            } catch Error(string memory reason) {
                require(
                    keccak256(bytes(reason)) == keccak256(bytes("insufficient gas")),
                    "unexpected revert reason"
                );
            } catch {
                // Out-of-gas inside derivePublicInputs also reverts cleanly (never returns false).
            }
        }
        require(adapter.verify{gas: threshold + 500_000}(honestProof, CLAIM_DIGEST), "valid proof rejected above threshold");
    }

    function testDeploymentLimits() public view {
        require(address(adapter).code.length <= 24576, "IxL3PlonkVerifier exceeds EIP-170");
        require(type(IxL3PlonkVerifier).creationCode.length <= 49152, "IxL3PlonkVerifier initcode exceeds EIP-3860");
    }
}

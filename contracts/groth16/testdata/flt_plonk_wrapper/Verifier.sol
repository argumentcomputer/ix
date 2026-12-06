// WARNING: GENERATED FROM A DEVELOPMENT TRAPDOOR SETUP — DO NOT DEPLOY
// No multi-party ceremony setup exists for this backend yet; anyone holding
// the setup trapdoors can forge arbitrary proofs accepted by this contract.

// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.28;

/// @title BN254 Groth16 Verifier
/// @notice Generated deterministically by ix-proof-compression pure-Rust Groth16.
/// @dev Compatible with IxGroth16Verifier (IGroth16Verifier.verifyProof).
contract Groth16Verifier_DEV_INSECURE_DO_NOT_DEPLOY {
    error InvalidProofLength();
    error PublicInputNotInField();
    error ProofInvalid();

    uint256 private constant PRECOMPILE_ADD = 0x06;
    uint256 private constant PRECOMPILE_MUL = 0x07;
    uint256 private constant PRECOMPILE_PAIRING = 0x08;

    // BN254 base field P and scalar field R.
    uint256 private constant P = 21888242871839275222246405745257275088696311157297823662689037894645226208583;
    uint256 private constant R = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

    // Verifying key: [alpha]_1
    uint256 private constant ALPHA_X = 6849864200851555480870024113646531066783627989108710462078004970794945863072;
    uint256 private constant ALPHA_Y = 1784883209957095942586255485763718352579413233617019295311396183033640788838;

    // Verifying key: -[beta]_2 (EIP-197 Fp2 order: c1 imaginary, c0 real)
    uint256 private constant BETA_NEG_X_C1 = 4129804469639342792177438241290877047367567823345001067511548976237056323947;
    uint256 private constant BETA_NEG_X_C0 = 20658217742082349201559978818377981105213298790197016203879825217192255667605;
    uint256 private constant BETA_NEG_Y_C1 = 17518845797144130087113334145752031439545537736881447697836381231693272906421;
    uint256 private constant BETA_NEG_Y_C0 = 21348850494946116228049906765589609923059503887885969115965630831631268739795;

    // Verifying key: -[gamma]_2
    uint256 private constant GAMMA_NEG_X_C1 = 11559732032986387107991004021392285783925812861821192530917403151452391805634;
    uint256 private constant GAMMA_NEG_X_C0 = 10857046999023057135944570762232829481370756359578518086990519993285655852781;
    uint256 private constant GAMMA_NEG_Y_C1 = 17805874995975841540914202342111839520379459829704422454583296818431106115052;
    uint256 private constant GAMMA_NEG_Y_C0 = 13392588948715843804641432497768002650278120570034223513918757245338268106653;

    // Verifying key: -[delta]_2
    uint256 private constant DELTA_NEG_X_C1 = 7048409380396317655943605708617439298367060290368156900930188147489805188366;
    uint256 private constant DELTA_NEG_X_C0 = 4726816633797379007325475436839330006009405499851265447626164182989732634242;
    uint256 private constant DELTA_NEG_Y_C1 = 12825633379953999147655782599855962917412787156233245702992867833143931067368;
    uint256 private constant DELTA_NEG_Y_C0 = 12384613318623686947162107024957224122861604555150990683008519477684330458831;

    // Public input query points IC[0..=2]
    uint256 private constant IC_0_X = 20774987912079461624142538829032314634821038868550038068286130501975995158408;
    uint256 private constant IC_0_Y = 17161161670045267765756115730713952748361399255852931061019739988114993588012;
    uint256 private constant IC_1_X = 15118645185158672592496181460155411615767256321280363580757118753941900126612;
    uint256 private constant IC_1_Y = 5068253312543700099684695477366261232620001793157464981404425348764982018618;
    uint256 private constant IC_2_X = 13720983124277765605028039170849419408008631449167665670437256093031320951056;
    uint256 private constant IC_2_Y = 24317545575123682139347538144670317508531733385332095757142132102065499875;

    function publicInputMSM(uint256[2] calldata publicInputs)
        private
        view
        returns (uint256 x, uint256 y)
    {
        bool success = true;
        assembly ("memory-safe") {
            let f := mload(0x40)
            let g := add(f, 0x40)
            let tmp := add(f, 0xa0)
            let s
            let callOk
            mstore(f, IC_0_X)
            mstore(add(f, 0x20), IC_0_Y)

            mstore(g, IC_1_X)
            mstore(add(g, 0x20), IC_1_Y)
            s := calldataload(publicInputs)
            mstore(add(g, 0x40), s)
            success := and(success, lt(s, R))
            mstore(tmp, 0)
            mstore(add(tmp, 0x20), 0)
            callOk := staticcall(gas(), PRECOMPILE_MUL, g, 0x60, tmp, 0x40)
            success := and(success, and(callOk, eq(returndatasize(), 0x40)))
            mstore(g, mload(tmp))
            mstore(add(g, 0x20), mload(add(tmp, 0x20)))
            mstore(tmp, 0)
            mstore(add(tmp, 0x20), 0)
            callOk := staticcall(gas(), PRECOMPILE_ADD, f, 0x80, tmp, 0x40)
            success := and(success, and(callOk, eq(returndatasize(), 0x40)))
            mstore(f, mload(tmp))
            mstore(add(f, 0x20), mload(add(tmp, 0x20)))

            mstore(g, IC_2_X)
            mstore(add(g, 0x20), IC_2_Y)
            s := calldataload(add(publicInputs, 32))
            mstore(add(g, 0x40), s)
            success := and(success, lt(s, R))
            mstore(tmp, 0)
            mstore(add(tmp, 0x20), 0)
            callOk := staticcall(gas(), PRECOMPILE_MUL, g, 0x60, tmp, 0x40)
            success := and(success, and(callOk, eq(returndatasize(), 0x40)))
            mstore(g, mload(tmp))
            mstore(add(g, 0x20), mload(add(tmp, 0x20)))
            mstore(tmp, 0)
            mstore(add(tmp, 0x20), 0)
            callOk := staticcall(gas(), PRECOMPILE_ADD, f, 0x80, tmp, 0x40)
            success := and(success, and(callOk, eq(returndatasize(), 0x40)))
            mstore(f, mload(tmp))
            mstore(add(f, 0x20), mload(add(tmp, 0x20)))

            x := mload(f)
            y := mload(add(f, 0x20))
        }
        if (!success) {
            revert PublicInputNotInField();
        }
    }

    /// @notice Verify a 256-byte uncompressed BN254 Groth16 proof.
    /// @dev Reverts on invalid length, non-canonical public inputs, invalid points, or pairing failure.
    function verifyProof(
        bytes calldata proof,
        uint256[2] calldata publicInputs
    ) external view {
        if (proof.length != 256) {
            revert InvalidProofLength();
        }
        (uint256 lx, uint256 ly) = publicInputMSM(publicInputs);

        bool success;
        assembly ("memory-safe") {
            let f := mload(0x40)
            // Copy A (64 B) || B (128 B) || C (64 B) = 256 bytes (0x100).
            calldatacopy(f, proof.offset, 0x100)

            // Reject non-canonical base-field coordinates (>= P) before ecPairing.
            let inField := 1
            for { let off := 0 } lt(off, 0x100) { off := add(off, 0x20) } {
                inField := and(inField, lt(mload(add(f, off)), P))
            }

            // Complete e(C, -delta)
            mstore(add(f, 0x100), DELTA_NEG_X_C1)
            mstore(add(f, 0x120), DELTA_NEG_X_C0)
            mstore(add(f, 0x140), DELTA_NEG_Y_C1)
            mstore(add(f, 0x160), DELTA_NEG_Y_C0)

            // e(alpha, -beta)
            mstore(add(f, 0x180), ALPHA_X)
            mstore(add(f, 0x1a0), ALPHA_Y)
            mstore(add(f, 0x1c0), BETA_NEG_X_C1)
            mstore(add(f, 0x1e0), BETA_NEG_X_C0)
            mstore(add(f, 0x200), BETA_NEG_Y_C1)
            mstore(add(f, 0x220), BETA_NEG_Y_C0)

            // e(L_pub, -gamma)
            mstore(add(f, 0x240), lx)
            mstore(add(f, 0x260), ly)
            mstore(add(f, 0x280), GAMMA_NEG_X_C1)
            mstore(add(f, 0x2a0), GAMMA_NEG_X_C0)
            mstore(add(f, 0x2c0), GAMMA_NEG_Y_C1)
            mstore(add(f, 0x2e0), GAMMA_NEG_Y_C0)

            if inField {
                let out := add(f, 0x300)
                mstore(out, 0)
                let pairOk := staticcall(gas(), PRECOMPILE_PAIRING, f, 0x300, out, 0x20)
                success := and(pairOk, and(eq(returndatasize(), 0x20), eq(mload(out), 1)))
            }
        }
        if (!success) {
            revert ProofInvalid();
        }
    }
}

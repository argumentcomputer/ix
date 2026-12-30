import LSpec
import IxCCAiur.Compression.KzgWire
import IxCCAiur.Compression.KzgPackedPure

/-! # Compiled LSpec Suite for `KzgWire` and `KzgPackedPure`

Migrated verbatim from inline `#guard` assertions in `KzgWire.lean` and `KzgPackedPure.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.KzgTests

namespace WireSection
open KzgWire

/-! ## Section 7: Pure-Lean Self-Checks (`#guard`) — BN254, BLS12-381, BLAKE3, Wire Formats -/

-- 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 & BLS12-381

private def bnG : G1Point := g1Gen bn254CurveParams
private def bn2G : G1Point := g1Double bn254CurveParams bnG
private def bn3G : G1Point := g1Add bn254CurveParams bn2G bnG
private def blsG : G1Point := g1Gen bls12381CurveParams
private def bls2G : G1Point := g1Double bls12381CurveParams blsG
private def bls3G : G1Point := g1Add bls12381CurveParams bls2G blsG


-- 2. 4-bit windowed `g1Msm` agrees identically with `g1MsmDirect` on real BN254 & BLS12-381

-- 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr

-- 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`

-- 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 affine words)

-- 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks + tampering rejection
-- Reject non-canonical Fq (>= bn254Fp) & off-curve x=5 on BN254 (5^3+3=128 non-residue) & bad infinity flags
-- Real ZCash/IETF BLS12-381 compressed G1 test vectors (matching ark_bls12_381 & BLS12381G1::to_bytes):
--   infinity = [0xc0, 0x00, ..., 0x00]
--   G1       = 97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
--   -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
private def blsIetfInfBytes : ByteList :=
  .cons 0xc0 (natToLeBytes 47 0)

private def blsIetfGenBytes : ByteList :=
  .cons 0x97 (.cons 0xf1 (.cons 0xd3 (.cons 0xa7 (.cons 0x31 (.cons 0x97 (.cons 0xd7 (.cons 0x94
  (.cons 0x26 (.cons 0x95 (.cons 0x63 (.cons 0x8c (.cons 0x4f (.cons 0xa9 (.cons 0xac (.cons 0x0f
  (.cons 0xc3 (.cons 0x68 (.cons 0x8c (.cons 0x4f (.cons 0x97 (.cons 0x74 (.cons 0xb9 (.cons 0x05
  (.cons 0xa1 (.cons 0x4e (.cons 0x3a (.cons 0x3f (.cons 0x17 (.cons 0x1b (.cons 0xac (.cons 0x58
  (.cons 0x6c (.cons 0x55 (.cons 0xe8 (.cons 0x3f (.cons 0xf9 (.cons 0x7a (.cons 0x1a (.cons 0xef
  (.cons 0xfb (.cons 0x3a (.cons 0xf0 (.cons 0x0a (.cons 0xdb (.cons 0x22 (.cons 0xc6 (.cons 0xbb
  .nil)))))))))))))))))))))))))))))))))))))))))))))))

private def blsIetfNegGenBytes : ByteList :=
  match blsIetfGenBytes with
  | .cons _ rest => .cons 0xb7 rest
  | .nil => .nil

-- Reject BLS12-381 non-canonical Fq (>= bls12381Fp), infinity aliases ([0xc0, ..., 1], [0xe0, 0, ...]),
-- missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0x40])
-- Accumulator chunks 4×u128 (BN254) and 6×u128 (BLS12-381)

-- 7. Official BLAKE3 test vectors ("", "abc", multi-block) + exact domain lengths (34, 25, 31)

-- 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG01, IXPSHC02)

-- 9. BLAKE3 derive_key vector parity + domain tag lengths
private def testV6MerkleLeafCtx : ByteList :=
  .cons 109 (.cons 117 (.cons 108 (.cons 116 (.cons 105 (.cons 45
  (.cons 115 (.cons 116 (.cons 97 (.cons 114 (.cons 107 (.cons 47
  (.cons 118 (.cons 54 (.cons 47 (.cons 109 (.cons 101 (.cons 114
  (.cons 107 (.cons 108 (.cons 101 (.cons 47 (.cons 108 (.cons 101
  (.cons 97 (.cons 102 .nil)))))))))))))))))))))))))


-- 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -ψ(P)`)
private def blsTorsionPt : G1Point :=
  { x := 4
    y := 1630892974828014537729259858097113969650871260980656934049590190201941782487224876496582135785777461178964897591404
    isInf := 0 }


-- 11. Key-binding transcript seed & structural preprocessed-height enforcement in `readPackedKey`

-- 12. BLS12-381 192-byte-anchor `IXAUSK02` acceptance + 128-byte cross-curve rejection

def suite : LSpec.Spec := LSpec.describe "KzgWire" do
  LSpec.itCheck "guard_001: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    bn254Fp % 4 == 3
  )
  LSpec.itCheck "guard_002: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    bls12381Fp % 4 == 3
  )
  LSpec.itCheck "guard_003: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    bn254CircuitParams.fqMod % 4 == 3
  )
  LSpec.itCheck "guard_004: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    bls12381CircuitParams.fqMod % 4 == 3
  )
  LSpec.itCheck "guard_005: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1OnCurve bn254CurveParams (g1Gen bn254CurveParams) == true
  )
  LSpec.itCheck "guard_006: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1OnCurve bls12381CurveParams (g1Gen bls12381CurveParams) == true
  )
  LSpec.itCheck "guard_007: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1OnCurve bn254CircuitParams (g1Gen bn254CircuitParams) == true
  )
  LSpec.itCheck "guard_008: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1OnCurve bls12381CircuitParams (g1Gen bls12381CircuitParams) == true
  )
  LSpec.itCheck "guard_009: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1ScalarMul bn254CurveParams 3 bnG == bn3G
  )
  LSpec.itCheck "guard_010: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1ScalarMul bn254CurveParams bn254Fr bnG == g1Inf
  )
  LSpec.itCheck "guard_011: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1ScalarMul bls12381CurveParams 3 blsG == bls3G
  )
  LSpec.itCheck "guard_012: 1. Curve constants, 2-adic generators, and G1 arithmetic on real BN254 &" (fun () =>
    g1ScalarMul bls12381CurveParams bls12381Fr blsG == g1Inf
  )
  LSpec.itCheck "guard_013: 2. 4-bit windowed `g1Msm` agrees identically with `g1MsmDirect` on real " (fun () =>
      let terms : G1TermList :=
        .cons { point := bnG, scalar := 1234567 }
        (.cons { point := bn2G, scalar := 9876543 }
        (.cons { point := bn3G, scalar := 42 } .nil))
      g1Msm bn254CurveParams terms == g1MsmDirect bn254CurveParams terms
  )
  LSpec.itCheck "guard_014: 2. 4-bit windowed `g1Msm` agrees identically with `g1MsmDirect` on real " (fun () =>
      let terms : G1TermList :=
        .cons { point := blsG, scalar := 1234567 }
        (.cons { point := bls2G, scalar := 9876543 }
        (.cons { point := bls3G, scalar := 42 } .nil))
      g1Msm bls12381CurveParams terms == g1MsmDirect bls12381CurveParams terms
  )
  LSpec.itCheck "guard_015: 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr" (fun () =>
    frMul bn254Fr 123456789 (frInv bn254Fr 123456789) == 1
  )
  LSpec.itCheck "guard_016: 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr" (fun () =>
    frDiv bn254Fr 999999 123456789 == frMul bn254Fr 999999 (frInv bn254Fr 123456789)
  )
  LSpec.itCheck "guard_017: 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr" (fun () =>
    frMul bls12381Fr 123456789 (frInv bls12381Fr 123456789) == 1
  )
  LSpec.itCheck "guard_018: 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr" (fun () =>
    frDiv bls12381Fr 999999 123456789 == frMul bls12381Fr 999999 (frInv bls12381Fr 123456789)
  )
  LSpec.itCheck "guard_019: 3. Ambient `Fr` ops on real BN254 Fr & BLS12-381 Fr" (fun () =>
    frIsZero 0 == 1 && frIsZero 7 == 0 && frEq 42 42 == 1 && frEq 42 43 == 0
  )
  LSpec.itCheck "guard_020: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqMulMod.check bn254Fp bn2G.x bn3G.y (fqMulMod bn254Fp bn2G.x bn3G.y) == true
  )
  LSpec.itCheck "guard_021: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqMulDivModCheck bn254Fp bn2G.x bn3G.y (fqMulDivMod bn254Fp bn2G.x bn3G.y) == true
  )
  LSpec.itCheck "guard_022: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqInvMod.check bn254Fp bn2G.x (fqInvMod bn254Fp bn2G.x) == true
  )
  LSpec.itCheck "guard_023: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqMulMod.check bls12381Fp bls2G.x bls3G.y (fqMulMod bls12381Fp bls2G.x bls3G.y) == true
  )
  LSpec.itCheck "guard_024: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqMulDivModCheck bls12381Fp bls2G.x bls3G.y (fqMulDivMod bls12381Fp bls2G.x bls3G.y) == true
  )
  LSpec.itCheck "guard_025: 4. Tier-2 `checked def` checkers on real BN254 `Fp` & BLS12-381 `Fp`" (fun () =>
    fqInvMod.check bls12381Fp bls2G.x (fqInvMod bls12381Fp bls2G.x) == true
  )
  LSpec.itCheck "guard_026: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
    limb4CanonicalBN254 (toLimb4 bn3G.x) && ofLimb4 (toLimb4 bn3G.x) == bn3G.x
  )
  LSpec.itCheck "guard_027: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
    limb5CanonicalBLS12381 (toLimb5 bls3G.x) && ofLimb5 (toLimb5 bls3G.x) == bls3G.x
  )
  LSpec.itCheck "guard_028: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
    fListLen (encodeAffinePairWords bn254CurveParams bn2G bn3G) == 18
  )
  LSpec.itCheck "guard_029: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
    fListLen (encodeAffinePairWords bls12381CurveParams bls2G bls3G) == 22
  )
  LSpec.itCheck "guard_030: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
      let ws := encodeAffinePairWords bn254CurveParams bn2G bn3G
      decodeAffinePointWords bn254CurveParams (fListTake ws 9) == bn2G &&
        decodeAffinePointWords bn254CurveParams (fListDrop ws 9) == bn3G
  )
  LSpec.itCheck "guard_031: 5. Limb packing (4×80b BN254 → 18 affine words, 5×80b BLS12-381 → 22 aff" (fun () =>
      let ws := encodeAffinePairWords bls12381CurveParams bls2G bls3G
      decodeAffinePointWords bls12381CurveParams (fListTake ws 11) == bls2G &&
        decodeAffinePointWords bls12381CurveParams (fListDrop ws 11) == bls3G
  )
  LSpec.itCheck "guard_032: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bn254CurveParams (g1ToBytes bn254CurveParams bnG)).point == bnG
  )
  LSpec.itCheck "guard_033: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bn254CurveParams (g1ToBytes bn254CurveParams (g1Neg bn254CurveParams bnG))).point == g1Neg bn254CurveParams bnG
  )
  LSpec.itCheck "guard_034: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bn254CurveParams (g1ToBytes bn254CurveParams bn3G)).point == bn3G
  )
  LSpec.itCheck "guard_035: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bn254CurveParams (g1ToBytes bn254CurveParams g1Inf)).point == g1Inf
  )
  LSpec.itCheck "guard_036: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bls12381CurveParams (g1ToBytes bls12381CurveParams blsG)).point == blsG
  )
  LSpec.itCheck "guard_037: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bls12381CurveParams (g1ToBytes bls12381CurveParams (g1Neg bls12381CurveParams blsG))).point == g1Neg bls12381CurveParams blsG
  )
  LSpec.itCheck "guard_038: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bls12381CurveParams (g1ToBytes bls12381CurveParams bls3G)).point == bls3G
  )
  LSpec.itCheck "guard_039: 6. Compressed G1 codec (32B BN254 & 48B BLS12-381) + accumulator chunks " (fun () =>
    (g1FromBytes bls12381CurveParams (g1ToBytes bls12381CurveParams g1Inf)).point == g1Inf
  )
  LSpec.itCheck "guard_040: Reject non-canonical Fq (>= bn254Fp) & off-curve x=5 on BN254 (5^3+3=128" (fun () =>
    (g1FromBytes bn254CurveParams (natToLeBytes 32 bn254Fp)).ok == 0
  )
  LSpec.itCheck "guard_041: Reject non-canonical Fq (>= bn254Fp) & off-curve x=5 on BN254 (5^3+3=128" (fun () =>
    (g1FromBytes bn254CurveParams (addLastByteFlag 64 (natToLeBytes 32 1))).ok == 0
  )
  LSpec.itCheck "guard_042: Reject non-canonical Fq (>= bn254Fp) & off-curve x=5 on BN254 (5^3+3=128" (fun () =>
    (g1FromBytes bn254CurveParams (addLastByteFlag 192 (natToLeBytes 32 0))).ok == 0
  )
  LSpec.itCheck "guard_043: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    g1ToBytes bls12381CurveParams g1Inf == blsIetfInfBytes
  )
  LSpec.itCheck "guard_044: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    (g1FromBytes bls12381CurveParams blsIetfInfBytes).ok == 1 &&
      (g1FromBytes bls12381CurveParams blsIetfInfBytes).point == g1Inf
  )
  LSpec.itCheck "guard_045: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    g1ToBytes bls12381CurveParams blsG == blsIetfGenBytes
  )
  LSpec.itCheck "guard_046: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    (g1FromBytes bls12381CurveParams blsIetfGenBytes).ok == 1 &&
      (g1FromBytes bls12381CurveParams blsIetfGenBytes).point == blsG
  )
  LSpec.itCheck "guard_047: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    g1ToBytes bls12381CurveParams (g1Neg bls12381CurveParams blsG) == blsIetfNegGenBytes
  )
  LSpec.itCheck "guard_048: -G1      = b7f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171ba" (fun () =>
    (g1FromBytes bls12381CurveParams blsIetfNegGenBytes).ok == 1 &&
      (g1FromBytes bls12381CurveParams blsIetfNegGenBytes).point == g1Neg bls12381CurveParams blsG
  )
  LSpec.itCheck "guard_049: missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0" (fun () =>
    (g1FromBytes bls12381CurveParams (byteRev (addLastByteFlag 128 (natToLeBytes 48 bls12381Fp)))).ok == 0
  )
  LSpec.itCheck "guard_050: missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0" (fun () =>
    (g1FromBytes bls12381CurveParams (byteRev (addLastByteFlag 192 (natToLeBytes 48 1)))).ok == 0
  )
  LSpec.itCheck "guard_051: missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0" (fun () =>
    (g1FromBytes bls12381CurveParams (.cons 0xe0 (natToLeBytes 47 0))).ok == 0
  )
  LSpec.itCheck "guard_052: missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0" (fun () =>
    (g1FromBytes bls12381CurveParams (addLastByteFlag 64 (natToLeBytes 48 0))).ok == 0
  )
  LSpec.itCheck "guard_053: missing 0x80 compressed bit, and old BN254-style LE infinity ([0, ..., 0" (fun () =>
    (g1FromBytes bls12381CurveParams (byteRev (natToLeBytes 48 bls12381G1X))).ok == 0
  )
  LSpec.itCheck "guard_054: Accumulator chunks 4×u128 (BN254) and 6×u128 (BLS12-381)" (fun () =>
      let ch := packAccumulator4 bn254CurveParams bn2G bn3G
      unpackAccumulator4 bn254CurveParams ch == (1, bn2G, bn3G)
  )
  LSpec.itCheck "guard_055: Accumulator chunks 4×u128 (BN254) and 6×u128 (BLS12-381)" (fun () =>
      let ch := packAccumulator6 bls12381CurveParams bls2G bls3G
      unpackAccumulator6 bls12381CurveParams ch == (1, bls2G, bls3G)
  )
  LSpec.itCheck "guard_056: 7. Official BLAKE3 test vectors ('', 'abc', multi-block) + exact domain " (fun () =>
    blake3Hash .nil ==
      { w0 := 0xb94913af, w1 := 0xa6a1f9f5, w2 := 0xea4d40a0, w3 := 0x49c9dc36
        w4 := 0xc925cb9b, w5 := 0xb712c1ad, w6 := 0xca939acc, w7 := 0x62321fe4 }
  )
  LSpec.itCheck "guard_057: 7. Official BLAKE3 test vectors ('', 'abc', multi-block) + exact domain " (fun () =>
    blake3Hash (.cons 97 (.cons 98 (.cons 99 .nil))) ==
      { w0 := 0xacb33764, w1 := 0x33514638, w2 := 0x753bb6ff, w3 := 0xb58d3a27
        w4 := 0x4658c548, w5 := 0x03db795d, w6 := 0x6c9c35fd, w7 := 0x859dbdd5 }
  )
  LSpec.itCheck "guard_058: 7. Official BLAKE3 test vectors ('', 'abc', multi-block) + exact domain " (fun () =>
    byteLen openDomainBytes == 34
  )
  LSpec.itCheck "guard_059: 7. Official BLAKE3 test vectors ('', 'abc', multi-block) + exact domain " (fun () =>
    byteLen batchDomainBytes == 25
  )
  LSpec.itCheck "guard_060: 7. Official BLAKE3 test vectors ('', 'abc', multi-block) + exact domain " (fun () =>
    byteLen foldDomainBytes == 31
  )
  LSpec.itCheck "guard_061: 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG" (fun () =>
      let cls : FListList := .cons (.cons 1 (.cons 7 .nil)) (.cons (.cons 42 .nil) .nil)
      let raw := encodeClaims cls
      (readClaims bn254CurveParams raw).ok == 1 &&
        (readClaims bn254CurveParams raw).claims == cls &&
        (readClaims bn254CurveParams (byteAppend raw (.cons 0 .nil))).ok == 0 &&
        (readClaims bn254CurveParams (.cons 0 raw)).ok == 0
  )
  LSpec.itCheck "guard_062: 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG" (fun () =>
      let badClaim := encodeClaims (.cons (.cons bn254Fr .nil) .nil)
      (readClaims bn254CurveParams badClaim).ok == 0
  )
  LSpec.itCheck "guard_063: 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG" (fun () =>
      let badBlsClaim := encodeClaims (.cons (.cons bls12381Fr .nil) .nil)
      (readClaims bls12381CurveParams badBlsClaim).ok == 0
  )
  LSpec.itCheck "guard_064: 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG" (fun () =>
      let polBn : ChainPolicy :=
        { anchors := natToLeBytes 128 12345
          glDigest := blake3HashWords (.cons 1 .nil)
          glEntry := 0
          bnDigest := blake3HashWords (.cons 2 .nil)
          bnEntry := 1 }
      let rawBn := encodeChainPolicy polBn
      let polBls : ChainPolicy :=
        { anchors := natToLeBytes 192 67890
          glDigest := blake3HashWords (.cons 3 .nil)
          glEntry := 0
          bnDigest := blake3HashWords (.cons 4 .nil)
          bnEntry := 1 }
      let rawBls := encodeChainPolicy polBls
      byteLen rawBn == 208 &&
        byteLen rawBls == 272 &&
        (readChainPolicy bn254CurveParams rawBn).ok == 1 &&
        (readChainPolicy bn254CurveParams rawBn).policy == polBn &&
        (readChainPolicy bn254CurveParams rawBls).ok == 0 &&
        (readChainPolicy bn254CurveParams (byteAppend rawBn (.cons 99 .nil))).ok == 0 &&
        (readChainPolicy bn254CurveParams (.cons 74 rawBn)).ok == 0 &&
        (readChainPolicy bls12381CurveParams rawBls).ok == 1 &&
        (readChainPolicy bls12381CurveParams rawBls).policy == polBls &&
        (readChainPolicy bls12381CurveParams rawBn).ok == 0 &&
        (readChainPolicy bls12381CurveParams (byteAppend rawBls (.cons 99 .nil))).ok == 0 &&
        (readChainPolicy bls12381CurveParams (.cons 74 rawBls)).ok == 0
  )
  LSpec.itCheck "guard_065: 8. Exact wire parser round-trips & tampering rejection (IXAUCL01, IXAUKG" (fun () =>
      let shs : MatrixShapeList := .cons { log := 2, width := 3, hasNext := 1 } .nil
      let commBn := mkPackedCommitment bn254CurveParams shs (.cons bn2G .nil)
      let commBls := mkPackedCommitment bls12381CurveParams shs (.cons bls2G .nil)
      (readPackedCommitment bn254CurveParams commBn.rawBytes).ok == 1 &&
        (readPackedCommitment bls12381CurveParams commBls.rawBytes).ok == 1 &&
        (readPackedCommitment bn254CurveParams (byteAppend commBn.rawBytes (.cons 1 .nil))).ok == 0
  )
  LSpec.itCheck "guard_066: 9. BLAKE3 derive_key vector parity + domain tag lengths" (fun () =>
    blake3HashWith blake3Iv 32 testV6MerkleLeafCtx ==
      { w0 := 0x77042819, w1 := 0x5A1DD04F, w2 := 0x2F8D0BB8, w3 := 0x39D27832
        w4 := 0x552A30F6, w5 := 0x546C9899, w6 := 0x8510A8EF, w7 := 0x83ECCD66 }
  )
  LSpec.itCheck "guard_067: 9. BLAKE3 derive_key vector parity + domain tag lengths" (fun () =>
    byteLen v6VkDomainBytes == 17
  )
  LSpec.itCheck "guard_068: 9. BLAKE3 derive_key vector parity + domain tag lengths" (fun () =>
    byteLen packedSystemKeyDomainBytes == 32
  )
  LSpec.itCheck "guard_069: 9. BLAKE3 derive_key vector parity + domain tag lengths" (fun () =>
    byteLen kzgKeySeedDomainBytes == 19
  )
  LSpec.itCheck "guard_070: 9. BLAKE3 derive_key vector parity + domain tag lengths" (fun () =>
    byteLen packedShplonkSeedTagBytes == 33
  )
  LSpec.itCheck "guard_071: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
    g1OnCurve bls12381CurveParams blsTorsionPt == true
  )
  LSpec.itCheck "guard_072: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
    g1SubgroupCheck bls12381CurveParams blsTorsionPt == false
  )
  LSpec.itCheck "guard_073: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
    g1SubgroupCheck bls12381CurveParams blsG == true
  )
  LSpec.itCheck "guard_074: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
    g1SubgroupCheck bls12381CurveParams bls3G == true
  )
  LSpec.itCheck "guard_075: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
    (g1FromBytes bls12381CurveParams (g1ToBytes bls12381CurveParams blsTorsionPt)).ok == 0
  )
  LSpec.itCheck "guard_076: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
      let badCh := packAccumulator6 bls12381CurveParams blsTorsionPt bls2G
      (unpackAccumulator6 bls12381CurveParams badCh).1 == 0
  )
  LSpec.itCheck "guard_077: 10. BLS12-381 prime-order G1 subgroup membership enforcement (`[x²]P = -" (fun () =>
      let shs : MatrixShapeList := .cons { log := 1, width := 1, hasNext := 0 } .nil
      let badComm := mkPackedCommitment bls12381CurveParams shs (.cons blsTorsionPt .nil)
      (readPackedCommitment bls12381CurveParams badComm.rawBytes).ok == 0
  )
  LSpec.itCheck "guard_078: 11. Key-binding transcript seed & structural preprocessed-height enforce" (fun () =>
      let c := bn254CurveParams
      let anchors := natToLeBytes 128 7
      let mkCirc (constVal prepH : Nat) : Circuit :=
        { shape := { m0 := 2, m1 := 1, m2 := prepH, m3 := 1, m4 := 1, m5 := 1, m6 := 1, m7 := 1 }
          nodes := .cons (.var 1 0 0) (.cons (.const constVal) (.cons (.sub 0 1) .nil))
          roots := .cons 2 .nil
          lookups := .nil
          mainNext := 0
          fixedNext := 0 }
      let fx1 := PackedFixed.some (mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil) (.cons bnG .nil))
      let fx2 := PackedFixed.some (mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil) (.cons bn2G .nil))
      let cs1 := CircuitList.cons (mkCirc 42 2) .nil
      let csMut := CircuitList.cons (mkCirc 43 2) .nil
      let csBadH := CircuitList.cons (mkCirc 42 3) .nil
      let csBadM1 := CircuitList.cons { mkCirc 42 2 with shape := { (mkCirc 42 2).shape with m1 := 2 } } .nil
      let csBadMw := CircuitList.cons
        { shape := { m0 := 2, m1 := 1, m2 := 2, m3 := 1, m4 := 0, m5 := 1, m6 := 1, m7 := 1 }
          nodes := .cons (.const 0) .nil, roots := .cons 0 .nil, lookups := .nil, mainNext := 0, fixedNext := 0 } .nil
      let csBadTrans := CircuitList.cons
        { shape := { m0 := 2, m1 := 2, m2 := 2, m3 := 1, m4 := 1, m5 := 1, m6 := 1, m7 := 1 }
          -- IsTransition^2 * Var^2 has d = 2 (m7 = 1, cap = 2) but tdeg = 2 >= cap!
          nodes := .cons (.var 1 0 0) (.cons .transition (.cons (.mul 0 0) (.cons (.mul 1 1) (.cons (.mul 2 3) .nil))))
          roots := .cons 4 .nil, lookups := .nil, mainNext := 0, fixedNext := 0 } .nil
      let boundSeed := bindPackedSeed c (.cons 1 .nil) cs1 fx1
      let goodKey : PackedKey :=
        { seed := boundSeed, maxLog := 2, budget := 2, generator := bnG, anchors, circuits := cs1, fixed := fx1 }
      let unboundKey : PackedKey := { goodKey with seed := .cons 1 .nil }
      let mutConstKey : PackedKey := { goodKey with circuits := csMut }
      let mutFixedKey : PackedKey := { goodKey with fixed := fx2 }
      let badHeightKey : PackedKey :=
        { goodKey with seed := bindPackedSeed c (.cons 1 .nil) csBadH fx1, circuits := csBadH }
      let badM1Key : PackedKey :=
        { goodKey with seed := bindPackedSeed c (.cons 1 .nil) csBadM1 fx1, circuits := csBadM1 }
      let badMwKey : PackedKey :=
        { goodKey with seed := bindPackedSeed c (.cons 1 .nil) csBadMw fx1, circuits := csBadMw }
      let badTransKey : PackedKey :=
        { goodKey with seed := bindPackedSeed c (.cons 1 .nil) csBadTrans fx1, circuits := csBadTrans }
      let infGenKey : PackedKey := { goodKey with generator := g1Inf }
      (readPackedKey c (encodePackedKey c goodKey)).ok == 1 &&
        (readPackedKey c (encodePackedKey c unboundKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c mutConstKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c mutFixedKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c badHeightKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c badM1Key)).ok == 0 &&
        (readPackedKey c (encodePackedKey c badMwKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c badTransKey)).ok == 0 &&
        (readPackedKey c (encodePackedKey c infGenKey)).ok == 0
  )
  LSpec.itCheck "guard_079: 12. BLS12-381 192-byte-anchor `IXAUSK02` acceptance + 128-byte cross-cur" (fun () =>
      let c := bls12381CurveParams
      let anchors192 := natToLeBytes 192 7
      let anchors128 := natToLeBytes 128 7
      let mkCirc (constVal prepH : Nat) : Circuit :=
        { shape := { m0 := 2, m1 := 1, m2 := prepH, m3 := 1, m4 := 1, m5 := 1, m6 := 1, m7 := 1 }
          nodes := .cons (.var 1 0 0) (.cons (.const constVal) (.cons (.sub 0 1) .nil))
          roots := .cons 2 .nil
          lookups := .nil
          mainNext := 0
          fixedNext := 0 }
      let fx := PackedFixed.some (mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil) (.cons blsG .nil))
      let cs := CircuitList.cons (mkCirc 42 2) .nil
      let boundSeed := bindPackedSeed c (.cons 1 .nil) cs fx
      let goodBlsKey : PackedKey :=
        { seed := boundSeed, maxLog := 2, budget := 2, generator := blsG, anchors := anchors192, circuits := cs, fixed := fx }
      let badAnchorBlsKey : PackedKey := { goodBlsKey with anchors := anchors128 }
      (readPackedKey c (encodePackedKey c goodBlsKey)).ok == 1 &&
        (readPackedKey c (encodePackedKey c goodBlsKey)).key == goodBlsKey &&
        byteLen (readPackedKey c (encodePackedKey c goodBlsKey)).key.anchors == 192 &&
        (readPackedKey c (encodePackedKey c badAnchorBlsKey)).ok == 0
  )

end WireSection

namespace PackedSection
open KzgWire
open KzgPackedPure

/-! ## Section 8: Honest Full Cryptographic Fixture Builder & Comprehensive `#guard` Suite

Constructs 100% honest, non-circular, real cryptographic `IXAUSK02` + `IXAUCL01` +
`IXAUKG01` + `IXAUSP01` proofs over BOTH:
- **Real 254-bit BN254** (`bn254CurveParams`, 32B G1, 18 affine-u80 words, real 7-round BLAKE3),
- **Real 381-bit BLS12-381** (`bls12381CurveParams`, 48B G1, 22 affine-u80 words, real 7-round BLAKE3),
and verifies:
1. Full `CompressNarrowFixed.stepV1` (stage 1) AND `CompressFinalNarrow.verifyAccumulatorV1`
   (stage 2, folding a non-trivial carried pairing pair `(prevA, prevB)` with `prevA + τ·prevB == O`),
2. Exact deferred pairing equation in the exponent: `A_fold + τ·B_fold == g1Inf` (`e(A, [1]₂)·e(B, [τ]₂) = 1`!)
   on BOTH BN254 AND BLS12-381,
3. Exact 18-word (BN254) and 22-word (BLS12-381) affine-u80 output round-trips,
4. Shared-fixed-slot (`PackedFixed.shared`, 2 circuits sharing 1 fixed matrix) verification,
5. Complete tampering rejection matrix across every wire format & cryptographic check! -/


/-- Build constant nodes for each field element in a claim row, returning `(nodes, argIds)`. -/
private def appendClaimConstNodes (row : FList) (startIdx : Nat) : NodeList × FList :=
  match row with
  | .nil => (.nil, .nil)
  | .cons v rest =>
    let (ns, ids) := appendClaimConstNodes rest (startIdx + 1)
    (.cons (.const v) ns, .cons startIdx ids)
termination_by structural row

private def nodeListAppend (a b : NodeList) : NodeList :=
  match a with
  | .nil => b
  | .cons h t => .cons h (nodeListAppend t b)
termination_by structural a

/-- Construct a real AIR circuit on domain `N = 2` (`H = {1, -1}`):
* `main` (2 cols): `main0(1)=5, main0(-1)=6`; `main1(1)=1, main1(-1)=0` (indicator of row 0);
* `fixed` (1 col, height 2): `fixed0(Y) = 1 + 7·(Y² - 1)` (`fixed0(1)=fixed0(-1)=1`, degree 2 → non-trivial `W1, W2`!);
* `stage2` (1 col): `stage2(1)=initial, stage2(-1)=0` (exact LogUp balancing every claim row to `nextAcc = 0`!);
* Root 0: `transition * (main0_next - main0 - fixed0) = (Y² - 1) * (-6 - 7Y)` → `Q_0(Y) = alpha * (-6 - 7Y)`. -/
private def buildRealCircuit (claimRow : FList) : Circuit :=
  let prefixNodes : NodeList :=
    .cons (.var 1 0 0)         -- 0: main[0]
    (.cons (.var 1 1 0)        -- 1: mainNext[0]
    (.cons (.var 0 0 0)        -- 2: fixed[0]
    (.cons (.var 1 0 1)        -- 3: main[1] (row-0 indicator)
    (.cons (.neg 3)            -- 4: -main[1] (multiplicity = -1 at row 0, 0 at row 1)
    .nil))))
  let (constNodes, argIds) := appendClaimConstNodes claimRow 5
  let tIdx := 5 + fListLen claimRow
  let suffixNodes : NodeList :=
    .cons .transition              -- tIdx: transition = X + 1
    (.cons (.add 0 2)              -- tIdx+1: main[0] + fixed[0]
    (.cons (.sub 1 (tIdx + 1))     -- tIdx+2: mainNext[0] - (main[0] + fixed[0])
    (.cons (.mul tIdx (tIdx + 2))  -- tIdx+3: transition * (...) [root 0]
    .nil)))
  let allNodes := nodeListAppend (nodeListAppend prefixNodes constNodes) suffixNodes
  { shape := { m0 := 2, m1 := 1, m2 := 2, m3 := 1, m4 := 2, m5 := 1, m6 := 2, m7 := 1 }
    nodes := allNodes
    roots := .cons (tIdx + 3) .nil
    lookups := .cons { multiplicity := 4, args := argIds } .nil
    mainNext := 1
    fixedNext := 0 }

/-- Build a real `IXAUSK02` packed key for `buildRealCircuit` (using secret `tau` for SRS `[τ^i]₁`). -/
private def buildRealKey (c : CurveParams) (tau : Nat) (anchors : ByteList)
    (claimRow : FList) : PackedKey :=
  let p := c.frMod
  let gen := g1Gen c
  let circ := buildRealCircuit claimRow
  -- fixed0(X) = 1 + 7*(X^2 - 1) = -6 + 7*X^2
  let tau2 := frMul p tau tau
  let fixedEvalTau := frAdd p 1 (frMul p 7 (frSub p tau2 1))
  let fixedCommPt := g1ScalarMul c fixedEvalTau gen
  let fixedShapes : MatrixShapeList := .cons { log := 1, width := 1, hasNext := 0 } .nil
  let fixedComm := mkPackedCommitment c fixedShapes (.cons fixedCommPt .nil)
  let circuits : CircuitList := .cons circ .nil
  let fixed : PackedFixed := .some fixedComm
  let baseSeed : ByteList := .cons 105 (.cons 120 (.cons 49 .nil)) -- "ix1"
  { seed := bindPackedSeed c baseSeed circuits fixed
    maxLog := 2
    budget := 2
    generator := gen
    anchors
    circuits
    fixed }

/-- Honest packed-SHPLONK prover for `buildRealKey` over any `CurveParams` (real BN254 or BLS12-381),
returning canonical `IXAUSP01` proof bytes whose deferred pairing satisfies `A + τ·B == O`! -/
private def proveRealKey (c : CurveParams) (tau : Nat) (key : PackedKey)
    (claims : FListList) : ByteList :=
  let p := c.frMod
  let gen := key.generator
  let inv2 := frInv p 2
  let tau2 := frMul p tau tau
  -- main0(Y) = 11/2 - (1/2)*Y, main1(Y) = (1 + Y)/2
  -- Pack 0 (main, 2 cols, capacity 2^(2-1)=2): P_main(X) = main0(X^2) + X * main1(X^2)
  let main0Tau2 := frSub p (frMul p 11 inv2) (frMul p inv2 tau2)
  let main1Tau2 := frMul p (frAdd p 1 tau2) inv2
  let pMainTau := frAdd p main0Tau2 (frMul p tau main1Tau2)
  let mainComm := mkPackedCommitment c (.cons { log := 1, width := 2, hasNext := 1 } .nil)
    (.cons (g1ScalarMul c pMainTau gen) .nil)
  let active : FList := .cons 1 .nil
  let logs : FList := .cons 1 .nil
  -- Replay transcript through beta, gamma
  let tr0 := observeKey key.seed key.circuits active key.fixed
  let tr1 := transcriptObserveBytes tr0 mainComm.rawBytes
  let tr2 := transcriptObserveFields tr1 logs
  let tr3 := transcriptObserveClaims tr2 claims
  let sBeta := transcriptSampleFr c tr3
  let tr4 := transcriptObserveField sBeta.transcript sBeta.challenge
  let sGamma := transcriptSampleFr c tr4
  let tr5 := transcriptObserveField sGamma.transcript sGamma.challenge
  let initial := claimsAccumulator p claims sBeta.challenge sGamma.challenge
  -- stage2(Y) = (initial / 2) * (1 + Y); Pack 1 (1 col, W=1): P_stage2(X) = stage2(X)
  let stage2Tau := frMul p (frMul p initial inv2) (frAdd p 1 tau)
  let stage2Comm := mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 1 } .nil)
    (.cons (g1ScalarMul c stage2Tau gen) .nil)
  let accumulators : FList := .cons 0 .nil
  let tr6 := transcriptObserveBytes tr5 stage2Comm.rawBytes
  let tr7 := transcriptObserveFields tr6 accumulators
  let sAlpha := transcriptSampleFr c tr7
  let alpha := sAlpha.challenge
  -- Q_0(Y) = alpha * (-6 - 7*Y); Pack 2 (1 col, W=1): P_quot(X) = Q_0(X)
  let neg6 := frNeg p 6
  let quotTau := frMul p alpha (frSub p neg6 (frMul p 7 tau))
  let quotComm := mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil)
    (.cons (g1ScalarMul c quotTau gen) .nil)
  let tr8 := transcriptObserveBytes sAlpha.transcript quotComm.rawBytes
  let sZeta := transcriptSampleFr c tr8
  let zeta := sZeta.challenge
  let g1 := twoAdicGen c 1 -- = -1 mod p
  let zetaNext := frMul p zeta g1
  -- Evaluate all polynomials at zeta and zetaNext
  let evalMain0 (y : Nat) := frSub p (frMul p 11 inv2) (frMul p inv2 y)
  let evalMain1 (y : Nat) := frMul p (frAdd p 1 y) inv2
  let evalStage2 (y : Nat) := frMul p (frMul p initial inv2) (frAdd p 1 y)
  let evalQuot (y : Nat) := frMul p alpha (frSub p neg6 (frMul p 7 y))
  let evalFixed (y : Nat) := frAdd p 1 (frMul p 7 (frSub p (frMul p y y) 1))
  let mo : FList3 := .cons
    (.cons (.cons (evalMain0 zeta) (.cons (evalMain1 zeta) .nil))
    (.cons (.cons (evalMain0 zetaNext) (.cons (evalMain1 zetaNext) .nil)) .nil)) .nil
  let so : FList3 := .cons
    (.cons (.cons (evalStage2 zeta) .nil)
    (.cons (.cons (evalStage2 zetaNext) .nil) .nil)) .nil
  let qo : FList3 := .cons (.cons (.cons (evalQuot zeta) .nil) .nil) .nil
  let fo : FList3 := .cons (.cons (.cons (evalFixed zeta) .nil) .nil) .nil
  -- Compute PCS transcript through gamma_pcs and z
  let tmpProof : PackedProof :=
    { active, logs, main := mainComm, stage2 := stage2Comm, quotient := quotComm
      accumulators, mainOpen := mo, stage2Open := so, quotientOpen := qo
      fixedOpen := .some fo, extras := .nil
      w1 := { point := g1Inf, rawBytes := g1ToBytes c g1Inf }
      w2 := { point := g1Inf, rawBytes := g1ToBytes c g1Inf } }
  let bf := buildFrames c key tmpProof
  let rounds := buildPcsRounds bf.frames mainComm stage2Comm quotComm key.fixed
  let trP1 := transcriptObserveBytes sZeta.transcript openDomainBytes
  let trP2 := transcriptObserveU64 trP1 (pcsRoundLen rounds)
  let trP3 := observeRounds c trP2 rounds zeta
  let rp := roundPacks trP3 rounds .nil key.maxLog
  let trP4 := transcriptObserveBytes rp.transcript batchDomainBytes
  let sGammaPcs := transcriptSampleFr c trP4
  let gp := sGammaPcs.challenge
  -- Honest Q_i(tau): Q_0 = 0, Q_1 = 0, Q_2(X) = -7*alpha, Q_3(X) = 7*(X + zeta)
  let gp2 := frMul p gp gp
  let gp3 := frMul p gp2 gp
  let q2Tau := frNeg p (frMul p 7 alpha)
  let q3Tau := frMul p 7 (frAdd p tau zeta)
  let w1Scalar := frAdd p (frMul p gp2 q2Tau) (frMul p gp3 q3Tau)
  let w1Pt := g1ScalarMul c w1Scalar gen
  let w1Bytes := g1ToBytes c w1Pt
  let trP5 := transcriptObserveBytes sGammaPcs.transcript w1Bytes
  let sZ := transcriptSampleFr c trP5
  let z := sZ.challenge
  -- Compute honest L(tau) and W2 = (L(tau) / (tau - z)) * G
  let wg := weighPacks c rp.packs gp z zeta 1 0 .nil
  -- Extract the 4 pack weights via weighSinglePack in exact pack order: [main, stage2, quot, fixed]
  let (_, wMain, rMain) := weighSinglePack c 1 1
    (.cons (evalMain0 zeta) (.cons (evalMain1 zeta) .nil))
    (.cons (evalMain0 zetaNext) (.cons (evalMain1 zetaNext) .nil)) z zeta 1
  let (_, wStage2, rStage2) := weighSinglePack c 1 1
    (.cons (evalStage2 zeta) .nil) (.cons (evalStage2 zetaNext) .nil) z zeta gp
  let (_, wQuot, rQuot) := weighSinglePack c 1 0
    (.cons (evalQuot zeta) .nil) .nil z zeta gp2
  let (_, wFixed, rFixed) := weighSinglePack c 1 0
    (.cons (evalFixed zeta) .nil) .nil z zeta gp3
  let pFixedTau := evalFixed tau
  let lTau :=
    frSub p
      (frAdd p
        (frAdd p (frSub p (frMul p wMain pMainTau) rMain)
                 (frSub p (frMul p wStage2 stage2Tau) rStage2))
        (frAdd p (frSub p (frMul p wQuot quotTau) rQuot)
                 (frSub p (frMul p wFixed pFixedTau) rFixed)))
      w1Scalar
  let _ := wg
  let w2Scalar := frDiv p lTau (frSub p tau z)
  let w2Pt := g1ScalarMul c w2Scalar gen
  let w2Bytes := g1ToBytes c w2Pt
  encodePackedProof
    { active, logs, main := mainComm, stage2 := stage2Comm, quotient := quotComm
      accumulators, mainOpen := mo, stage2Open := so, quotientOpen := qo
      fixedOpen := .some fo, extras := .nil
      w1 := { point := w1Pt, rawBytes := w1Bytes }
      w2 := { point := w2Pt, rawBytes := w2Bytes } }

/-- Build a stage-1 CompressGL claim row `[1, glEntry, 0×8, statement×8]`. -/
private def mkStage1Claim (glEntry : Nat) (stmt : DigestWords) : FList :=
  .cons 1 (.cons glEntry
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons stmt.d0 (.cons stmt.d1 (.cons stmt.d2 (.cons stmt.d3
  (.cons stmt.d4 (.cons stmt.d5 (.cons stmt.d6 (.cons stmt.d7 .nil)))))))))))))))))

/-- Build a stage-2 narrow 2-chunk claim covering `[policyDigest(8), prevStage, statement(8), accChunks]`. -/
private def mkStage2ClaimRows (policyDigest : DigestWords) (prevStage : Nat)
    (stmt : DigestWords) (accChunks : FList) : FListList × ClaimHeaderList :=
  let chunk0 : FList :=
    .cons policyDigest.d0 (.cons policyDigest.d1 (.cons policyDigest.d2 (.cons policyDigest.d3
    (.cons policyDigest.d4 (.cons policyDigest.d5 (.cons policyDigest.d6 (.cons policyDigest.d7
    (.cons prevStage .nil))))))))
  let chunk1 : FList :=
    .cons stmt.d0 (.cons stmt.d1 (.cons stmt.d2 (.cons stmt.d3
    (.cons stmt.d4 (.cons stmt.d5 (.cons stmt.d6 (.cons stmt.d7 accChunks)))))))
  let row0 : FList := .cons 7 (.cons 100 chunk0)
  let row1 : FList := .cons 8 (.cons 100 chunk1)
  let hdrs : ClaimHeaderList :=
    .cons { tag := 7, owner := 100, width := fListLen chunk0 }
    (.cons { tag := 8, owner := 100, width := fListLen chunk1 } .nil)
  (.cons row0 (.cons row1 .nil), hdrs)

/-- Append `count` main-column `.var 1 0 (colStart + j)` nodes starting at `nextId`. -/
private def appendMainVarNodes (colStart count nextId : Nat) : NodeList × FList :=
  match count with
  | 0 => (.nil, .nil)
  | n + 1 =>
    let (restNodes, restIds) := appendMainVarNodes (colStart + 1) n (nextId + 1)
    (.cons (.var 1 0 colStart) restNodes, .cons nextId restIds)

private def fListConcat (a b : FList) : FList :=
  match a with
  | .nil => b
  | .cons h t => .cons h (fListConcat t b)

/-- Build a 2-lookup circuit matching 2 stage-2 claim rows of widths `(len0, len1)`
on `N = 2` (`H = {1, -1}`), reading claim fields from constant main columns so the
key is independent of the claim payload (matching real `CompressNarrowFixed` keys):
* Row 0 (`X = 1`): `main1 = 1` → lookup 0 has multiplicity `-main1 = -1` matching `row0`,
* Row 1 (`X = -1`): `1 - main1 = 1` → lookup 1 has multiplicity `-(1 - main1) = -1` matching `row1`! -/
private def buildRealCircuit2Claims (len0 len1 : Nat) : Circuit :=
  let prefixNodes : NodeList :=
    .cons (.var 1 0 0)         -- 0: main[0]
    (.cons (.var 1 1 0)        -- 1: mainNext[0]
    (.cons (.var 0 0 0)        -- 2: fixed[0]
    (.cons (.var 1 0 1)        -- 3: main[1] (1 at X=1, 0 at X=-1)
    (.cons (.neg 3)            -- 4: -main[1] (-1 at X=1, 0 at X=-1)
    (.cons (.const 1)          -- 5: 1
    (.cons (.sub 3 5)          -- 6: main[1] - 1 (0 at X=1, -1 at X=-1)
    .nil))))))
  let (ns0, ids0) := appendMainVarNodes 2 len0 7
  let (ns1, ids1) := appendMainVarNodes (2 + len0) len1 (7 + len0)
  let tIdx := 7 + len0 + len1
  let suffixNodes : NodeList :=
    .cons .transition              -- tIdx: transition = X + 1
    (.cons (.add 0 2)              -- tIdx+1: main[0] + fixed[0]
    (.cons (.sub 1 (tIdx + 1))     -- tIdx+2: mainNext[0] - (main[0] + fixed[0])
    (.cons (.mul tIdx (tIdx + 2))  -- tIdx+3: transition * (...) [root 0]
    .nil)))
  let allNodes := nodeListAppend (nodeListAppend (nodeListAppend prefixNodes ns0) ns1) suffixNodes
  { shape := { m0 := 2, m1 := 3, m2 := 2, m3 := 1, m4 := 2 + len0 + len1, m5 := 1, m6 := 2, m7 := 2 }
    nodes := allNodes
    roots := .cons (tIdx + 3) .nil
    lookups := .cons { multiplicity := 4, args := ids0 }
               (.cons { multiplicity := 6, args := ids1 } .nil)
    mainNext := 1
    fixedNext := 0 }

/-- Build the fixed stage-2 narrow predecessor key for `buildRealCircuit2Claims len0 len1`,
independent of the claim values so its BLAKE3 digest can be pinned in `ChainPolicy.bnDigest`. -/
private def buildStage2Key (c : CurveParams) (tau : Nat) (anchors : ByteList)
    (len0 len1 : Nat) : PackedKey :=
  let p := c.frMod
  let gen := g1Gen c
  let tau2 := frMul p tau tau
  let circ := buildRealCircuit2Claims len0 len1
  let fixedEvalTau := frAdd p 1 (frMul p 7 (frSub p tau2 1))
  let fixedComm := mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil)
    (.cons (g1ScalarMul c fixedEvalTau gen) .nil)
  let circuits : CircuitList := .cons circ .nil
  let fixed : PackedFixed := .some fixedComm
  let baseSeed : ByteList := .cons 105 (.cons 120 (.cons 50 .nil)) -- "ix2"
  { seed := bindPackedSeed c baseSeed circuits fixed
    maxLog := 6, budget := 2, generator := gen, anchors
    circuits, fixed }

/-- Honest prover for `buildStage2Key` (stage 2 narrow predecessor with 2 claim chunks!). -/
private def proveStage2Key (c : CurveParams) (tau : Nat) (key : PackedKey)
    (row0 row1 : FList) : ByteList :=
  let p := c.frMod
  let gen := key.generator
  let inv2 := frInv p 2
  let claims : FListList := .cons row0 (.cons row1 .nil)
  let claimCols := fListConcat row0 row1
  let w := 2 + fListLen claimCols
  let tauW := frPowU32 p tau w
  let main0TauW := frSub p (frMul p 11 inv2) (frMul p inv2 tauW)
  let main1TauW := frMul p (frAdd p 1 tauW) inv2
  let claimsPolyTau := frMul p (frMul p tau tau) (polynomial p claimCols tau)
  let pMainTau := frAdd p (frAdd p main0TauW (frMul p tau main1TauW)) claimsPolyTau
  let mainComm := mkPackedCommitment c (.cons { log := 1, width := w, hasNext := 1 } .nil)
    (.cons (g1ScalarMul c pMainTau gen) .nil)
  let active : FList := .cons 1 .nil
  let logs : FList := .cons 1 .nil
  let tr0 := observeKey key.seed key.circuits active key.fixed
  let tr1 := transcriptObserveBytes tr0 mainComm.rawBytes
  let tr2 := transcriptObserveFields tr1 logs
  let tr3 := transcriptObserveClaims tr2 claims
  let sBeta := transcriptSampleFr c tr3
  let tr4 := transcriptObserveField sBeta.transcript sBeta.challenge
  let sGamma := transcriptSampleFr c tr4
  let tr5 := transcriptObserveField sGamma.transcript sGamma.challenge
  let beta := sBeta.challenge
  let gamma := sGamma.challenge
  let d0 := frAdd p beta (fingerprint p row0 gamma)
  let d1 := frAdd p beta (fingerprint p row1 gamma)
  let invD0 := frInv p d0
  let invD1 := frInv p d1
  let initial := frAdd p invD0 invD1
  -- On row 0 (X=1): stage2(-1) - stage2(1) = -invD0; on row 1 (X=-1): stage2(1) - initial - stage2(-1) = -invD1!
  -- Choose stage2(1) = initial, stage2(-1) = invD1!
  -- Check row 0: invD1 - initial = -invD0! Check row 1: initial - initial - invD1 = -invD1!
  let s2_0 := initial
  let s2_1 := invD1
  let s2A := frMul p (frAdd p s2_0 s2_1) inv2
  let s2B := frMul p (frSub p s2_0 s2_1) inv2
  let evalStage2 (y : Nat) := frAdd p s2A (frMul p s2B y)
  let stage2Tau := evalStage2 tau
  let stage2Comm := mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 1 } .nil)
    (.cons (g1ScalarMul c stage2Tau gen) .nil)
  let accumulators : FList := .cons 0 .nil
  let tr6 := transcriptObserveBytes tr5 stage2Comm.rawBytes
  let tr7 := transcriptObserveFields tr6 accumulators
  let sAlpha := transcriptSampleFr c tr7
  let alpha := sAlpha.challenge
  -- LogUp constraint vanishes identically at X=1 and X=-1 and has degree 1 in X -> identically 0!
  --Wait: check degree of product * (stage2(-X) + injection(X) - stage2(X)) - (m0*d1 + m1*d0):
  -- product = d0*d1 (constant!), delta(X) has deg 1, numerator = -main1(X)*d1 + (main1(X)-1)*d0 has deg 1!
  -- A degree-1 polynomial vanishing at BOTH X=1 and X=-1 is IDENTICALLY ZERO!
  -- So folded(X) = alpha * root0(X) = (X^2 - 1) * alpha * (-6 - 7X) STILL!
  let neg6 := frNeg p 6
  let tau2 := frMul p tau tau
  let quotTau := frMul p alpha (frSub p neg6 (frMul p 7 tau2))
  let quotComm := mkPackedCommitment c (.cons { log := 1, width := 2, hasNext := 0 } .nil)
    (.cons (g1ScalarMul c quotTau gen) .nil)
  let tr8 := transcriptObserveBytes sAlpha.transcript quotComm.rawBytes
  let sZeta := transcriptSampleFr c tr8
  let zeta := sZeta.challenge
  let zetaNext := frMul p zeta (twoAdicGen c 1)
  let evalMain0 (y : Nat) := frSub p (frMul p 11 inv2) (frMul p inv2 y)
  let evalMain1 (y : Nat) := frMul p (frAdd p 1 y) inv2
  let evalQuot (y : Nat) := frMul p alpha (frSub p neg6 (frMul p 7 y))
  let evalFixed (y : Nat) := frAdd p 1 (frMul p 7 (frSub p (frMul p y y) 1))
  let mainAtZeta := .cons (evalMain0 zeta) (.cons (evalMain1 zeta) claimCols)
  let mainAtZetaNext := .cons (evalMain0 zetaNext) (.cons (evalMain1 zetaNext) claimCols)
  let mo : FList3 := .cons (.cons mainAtZeta (.cons mainAtZetaNext .nil)) .nil
  let so : FList3 := .cons
    (.cons (.cons (evalStage2 zeta) .nil)
    (.cons (.cons (evalStage2 zetaNext) .nil) .nil)) .nil
  let qo : FList3 := .cons (.cons (.cons (evalQuot zeta) (.cons 0 .nil)) .nil) .nil
  let fo : FList3 := .cons (.cons (.cons (evalFixed zeta) .nil) .nil) .nil
  let tmpProof : PackedProof :=
    { active, logs, main := mainComm, stage2 := stage2Comm, quotient := quotComm
      accumulators, mainOpen := mo, stage2Open := so, quotientOpen := qo
      fixedOpen := .some fo, extras := .nil
      w1 := { point := g1Inf, rawBytes := g1ToBytes c g1Inf }
      w2 := { point := g1Inf, rawBytes := g1ToBytes c g1Inf } }
  let bf := buildFrames c key tmpProof
  let rounds := buildPcsRounds bf.frames mainComm stage2Comm quotComm key.fixed
  let trP1 := transcriptObserveBytes sZeta.transcript openDomainBytes
  let trP2 := transcriptObserveU64 trP1 (pcsRoundLen rounds)
  let trP3 := observeRounds c trP2 rounds zeta
  let rp := roundPacks trP3 rounds .nil key.maxLog
  let trP4 := transcriptObserveBytes rp.transcript batchDomainBytes
  let sGammaPcs := transcriptSampleFr c trP4
  let gp := sGammaPcs.challenge
  let gp2 := frMul p gp gp
  let gp3 := frMul p gp2 gp
  let q2Tau := frNeg p (frMul p 7 alpha)
  let q3Tau := frMul p 7 (frAdd p tau zeta)
  let w1Scalar := frAdd p (frMul p gp2 q2Tau) (frMul p gp3 q3Tau)
  let w1Pt := g1ScalarMul c w1Scalar gen
  let w1Bytes := g1ToBytes c w1Pt
  let trP5 := transcriptObserveBytes sGammaPcs.transcript w1Bytes
  let sZ := transcriptSampleFr c trP5
  let z := sZ.challenge
  let (_, wMain, rMain) := weighSinglePack c 1 1 mainAtZeta mainAtZetaNext z zeta 1
  let (_, wStage2, rStage2) := weighSinglePack c 1 1
    (.cons (evalStage2 zeta) .nil) (.cons (evalStage2 zetaNext) .nil) z zeta gp
  let (_, wQuot, rQuot) := weighSinglePack c 1 0
    (.cons (evalQuot zeta) (.cons 0 .nil)) .nil z zeta gp2
  let (_, wFixed, rFixed) := weighSinglePack c 1 0
    (.cons (evalFixed zeta) .nil) .nil z zeta gp3
  let pFixedTau := evalFixed tau
  let lTau :=
    frSub p
      (frAdd p
        (frAdd p (frSub p (frMul p wMain pMainTau) rMain)
                 (frSub p (frMul p wStage2 stage2Tau) rStage2))
        (frAdd p (frSub p (frMul p wQuot quotTau) rQuot)
                 (frSub p (frMul p wFixed pFixedTau) rFixed)))
      w1Scalar
  let w2Scalar := frDiv p lTau (frSub p tau z)
  let w2Pt := g1ScalarMul c w2Scalar gen
  let w2Bytes := g1ToBytes c w2Pt
  encodePackedProof
    { active, logs, main := mainComm, stage2 := stage2Comm, quotient := quotComm
      accumulators, mainOpen := mo, stage2Open := so, quotientOpen := qo
      fixedOpen := .some fo, extras := .nil
      w1 := { point := w1Pt, rawBytes := w1Bytes }
      w2 := { point := w2Pt, rawBytes := w2Bytes } }

/-- Helper to check the deferred pairing equation `e(A, [1]₂) · e(B, [τ]₂) = 1` in the exponent:
`A + τ · B == g1Inf` (with non-trivial `A ≠ g1Inf`, `B ≠ g1Inf`). -/
private def pairingHoldsInExponent (c : CurveParams) (tau : Nat) (A B : G1Point) : Bool :=
  (A != g1Inf) && (B != g1Inf) && g1OnCurve c A && g1OnCurve c B &&
    (g1Add c A (g1ScalarMul c tau B) == g1Inf)

/-- End-to-end fixture bundle verifying BOTH `CompressNarrowFixed.stepV1` (stage 1) AND
`CompressFinalNarrow.verifyAccumulatorV1` (stage 2, folding the carried stage-1 accumulator)
plus key/proof wire round-trips and pairing validity for any `CurveParams`! -/
private def runFullTwoStagePipeline (c : CurveParams) (tau : Nat) :
    Bool × StepV1Result × FinalVerifyResult × ByteList × ByteList × ByteList × PackedKey × FinalConfig :=
  let anchors := natToLeBytes c.anchorByteLen 0x5A3C1E79
  let stmtLow := 0x0123456789ABCDEF
  let stmtHigh := 0x1122334455667788
  let (_, stmt) := statementFromLimbs stmtLow stmtHigh
  let glEntry := 3
  let bnEntry := 5
  -- Stage 1: CompressNarrowFixed.stepV1
  let s1ClaimRow := mkStage1Claim glEntry stmt
  let s1Key := buildRealKey c tau anchors s1ClaimRow
  let s1KeyBytes := encodePackedKey c s1Key
  let s1KeyDig := blake3HashWords s1KeyBytes
  let s1KeyRoundtrip := (readPackedKey c s1KeyBytes).ok == 1
  -- Stage 2 key is fixed (independent of claim payload), so its digest pins `pol.bnDigest`!
  let s2Len1 := if c.affineWords == 18 then 14 else 16
  let s2Key := buildStage2Key c tau anchors 11 s2Len1
  let s2KeyBytes := encodePackedKey c s2Key
  let s2KeyDig := blake3HashWords s2KeyBytes
  let s2KeyRoundtrip := (readPackedKey c s2KeyBytes).ok == 1
  let s1ClaimsBytes := encodeClaims (.cons s1ClaimRow .nil)
  let s1ProofBytes := proveRealKey c tau s1Key (.cons s1ClaimRow .nil)
  let s1ProofRoundtrip := (readPackedProof c s1ProofBytes).ok == 1
  let pol : ChainPolicy :=
    { anchors, glDigest := s1KeyDig, glEntry, bnDigest := s2KeyDig, bnEntry }
  let polBytes := encodeChainPolicy pol
  let polDig := blake3HashWords polBytes
  let stepRes := stepV1 c s1Key s1KeyDig polDig 1 stmt polBytes s1ClaimsBytes s1ProofBytes
  -- Stage 2: CompressFinalNarrow.verifyAccumulatorV1 folding stage-1's non-trivial (A1, B1)!
  let (s2ClaimRows, hdrs) := mkStage2ClaimRows polDig 1 stmt stepRes.chunks
  let (row0, row1) := match s2ClaimRows with
    | .cons r0 (.cons r1 .nil) => (r0, r1)
    | _ => (.nil, .nil)
  let s2ProofBytes := proveStage2Key c tau s2Key row0 row1
  let s2ProofRoundtrip := (readPackedProof c s2ProofBytes).ok == 1
  let s2ClaimsBytes := encodeClaims s2ClaimRows
  let cfg : FinalConfig :=
    { policyDigest := polDig, expectedAnchors := anchors, stage := 2
      keyDigest := s2KeyDig, headers := hdrs }
  let finalRes := verifyAccumulatorV1 c cfg s2Key stmtLow stmtHigh polBytes s2ClaimsBytes s2ProofBytes
  let allWireOk := s1KeyRoundtrip && s1ProofRoundtrip && s2KeyRoundtrip && s2ProofRoundtrip
  (allWireOk, stepRes, finalRes, polBytes, s2ClaimsBytes, s2ProofBytes, s2Key, cfg)

-- 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `CompressFinalNarrow`)!
private def bn254Run := runFullTwoStagePipeline bn254CurveParams 77777


-- 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` → `CompressFinalNarrow`)!
private def bls12381Run := runFullTwoStagePipeline bls12381CurveParams 88888


-- 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) & cross-curve negative controls!

-- 3. Comprehensive tampering rejection matrix on real BN254 & BLS12-381 pipelines!
--    (wrong policy digest, wrong stage, wrong anchors, wrong header tag, bad proof magic,
--     trailing byte on policy/claims/proof/key, tampered quotient, tampered SHPLONK witness!)
private def bnPolBytes := bn254Run.2.2.2.1
private def bnClaimsBytes := bn254Run.2.2.2.2.1
private def bnProofBytes := bn254Run.2.2.2.2.2.1
private def bnS2Key := bn254Run.2.2.2.2.2.2.1
private def bnCfg := bn254Run.2.2.2.2.2.2.2

-- Wrong policy digest rejected

-- Unauthorized narrow predecessor key digest (`cfg.keyDigest ≠ policy.bnDigest`) rejected (M-1)

-- Wrong stage rejected (stage = 1 in terminal, stage = 3 mismatching prevStage = 1)

-- Wrong expected anchors rejected

-- Wrong statement rejected

-- Wrong narrow claim header tag rejected

-- Trailing byte rejected on policy, claims, proof, and key

-- Tampered quotient opening rejected by `verifyPacked`!

-- Tampered SHPLONK opening witness `W1` fails pairing check `A + τ·B ≠ O` on BOTH BN254 & BLS12-381!


-- Stage-1 `stepV1` tampering: wrong stage (`stage = 2`), unauthorized key digest

-- 4. Shared-fixed-slot (`PackedFixed.shared`, 2 circuits sharing 1 fixed slot) check!

-- 4b. Key-binding transcript seed & BLS12-381 prime-order G1 subgroup rejection in `verifyPacked`!

private def blsTorsionPoint : G1Point :=
  { x := 4
    y := 1630892974828014537729259858097113969650871260980656934049590190201941782487224876496582135785777461178964897591404
    isInf := 0 }


-- 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-checks!

def suite : LSpec.Spec := LSpec.describe "KzgPackedPure" do
  LSpec.itCheck "guard_001: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    bn254Run.1 == true
  )
  LSpec.itCheck "guard_002: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    bn254Run.2.1.ok == 1
  )
  LSpec.itCheck "guard_003: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    fListLen bn254Run.2.1.chunks == 4
  )
  LSpec.itCheck "guard_004: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    pairingHoldsInExponent bn254CurveParams 77777 bn254Run.2.1.a bn254Run.2.1.b == true
  )
  LSpec.itCheck "guard_005: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    bn254Run.2.2.1.ok == 1
  )
  LSpec.itCheck "guard_006: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    fListLen bn254Run.2.2.1.affineWords == 18
  )
  LSpec.itCheck "guard_007: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
    pairingHoldsInExponent bn254CurveParams 77777 bn254Run.2.2.1.a bn254Run.2.2.1.b == true
  )
  LSpec.itCheck "guard_008: 1. REAL 254-bit BN254 full 2-stage pipeline (`CompressNarrowFixed` → `Co" (fun () =>
      let ws := bn254Run.2.2.1.affineWords
      decodeAffinePointWords bn254CurveParams (fListTake ws 9) == bn254Run.2.2.1.a &&
        decodeAffinePointWords bn254CurveParams (fListDrop ws 9) == bn254Run.2.2.1.b
  )
  LSpec.itCheck "guard_009: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    bls12381Run.1 == true
  )
  LSpec.itCheck "guard_010: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    bls12381Run.2.1.ok == 1
  )
  LSpec.itCheck "guard_011: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    fListLen bls12381Run.2.1.chunks == 6
  )
  LSpec.itCheck "guard_012: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    pairingHoldsInExponent bls12381CurveParams 88888 bls12381Run.2.1.a bls12381Run.2.1.b == true
  )
  LSpec.itCheck "guard_013: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    bls12381Run.2.2.1.ok == 1
  )
  LSpec.itCheck "guard_014: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    fListLen bls12381Run.2.2.1.affineWords == 22
  )
  LSpec.itCheck "guard_015: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
    pairingHoldsInExponent bls12381CurveParams 88888 bls12381Run.2.2.1.a bls12381Run.2.2.1.b == true
  )
  LSpec.itCheck "guard_016: 2. REAL 381-bit BLS12-381 full 2-stage pipeline (`CompressNarrowFixed` →" (fun () =>
      let ws := bls12381Run.2.2.1.affineWords
      decodeAffinePointWords bls12381CurveParams (fListTake ws 11) == bls12381Run.2.2.1.a &&
        decodeAffinePointWords bls12381CurveParams (fListDrop ws 11) == bls12381Run.2.2.1.b
  )
  LSpec.itCheck "guard_017: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    byteLen bn254Run.2.2.2.1 == 208
  )
  LSpec.itCheck "guard_018: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    byteLen bls12381Run.2.2.2.1 == 272
  )
  LSpec.itCheck "guard_019: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    byteLen bls12381Run.2.2.2.2.2.2.1.anchors == 192
  )
  LSpec.itCheck "guard_020: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    (readChainPolicy bls12381CurveParams bls12381Run.2.2.2.1).ok == 1
  )
  LSpec.itCheck "guard_021: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    (readChainPolicy bls12381CurveParams bn254Run.2.2.2.1).ok == 0
  )
  LSpec.itCheck "guard_022: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
    (readChainPolicy bn254CurveParams bls12381Run.2.2.2.1).ok == 0
  )
  LSpec.itCheck "guard_023: 2b. Curve-specific IXAUKG01 policy width (208B BN254 vs 272B BLS12-381) " (fun () =>
      let blsClaimsBytes := bls12381Run.2.2.2.2.1
      let blsProofBytes := bls12381Run.2.2.2.2.2.1
      let blsS2Key := bls12381Run.2.2.2.2.2.2.1
      let blsCfg := bls12381Run.2.2.2.2.2.2.2
      let anchors128 := natToLeBytes 128 0x5A3C1E79
      let pol128 : ChainPolicy :=
        { anchors := anchors128
          glDigest := blsCfg.keyDigest
          glEntry := 3
          bnDigest := blsCfg.keyDigest
          bnEntry := 5 }
      let pol128Bytes := encodeChainPolicy pol128
      let pol128Dig := blake3HashWords pol128Bytes
      let cfg128 : FinalConfig := { blsCfg with policyDigest := pol128Dig, expectedAnchors := anchors128 }
      let key128 : PackedKey := { blsS2Key with anchors := anchors128 }
      byteLen pol128Bytes == 208 &&
        (readPackedKey bls12381CurveParams (encodePackedKey bls12381CurveParams blsS2Key)).ok == 1 &&
        (readPackedKey bls12381CurveParams (encodePackedKey bls12381CurveParams key128)).ok == 0 &&
        (verifyAccumulatorV1 bls12381CurveParams cfg128 key128
          0x0123456789ABCDEF 0x1122334455667788 pol128Bytes blsClaimsBytes blsProofBytes).ok == 0
  )
  LSpec.itCheck "guard_024: Wrong policy digest rejected" (fun () =>
      let badCfg : FinalConfig :=
        { bnCfg with policyDigest := { bnCfg.policyDigest with d0 := bnCfg.policyDigest.d0 + 1 } }
      (verifyAccumulatorV1 bn254CurveParams badCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_025: Unauthorized narrow predecessor key digest (`cfg.keyDigest ≠ policy.bnDi" (fun () =>
      let badCfg : FinalConfig :=
        { bnCfg with keyDigest := { bnCfg.keyDigest with d0 := bnCfg.keyDigest.d0 + 1 } }
      (verifyAccumulatorV1 bn254CurveParams badCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_026: Wrong stage rejected (stage = 1 in terminal, stage = 3 mismatching prevS" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams { bnCfg with stage := 1 } bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_027: Wrong stage rejected (stage = 1 in terminal, stage = 3 mismatching prevS" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams { bnCfg with stage := 3 } bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_028: Wrong expected anchors rejected" (fun () =>
      let badCfg : FinalConfig := { bnCfg with expectedAnchors := natToLeBytes 128 999999 }
      (verifyAccumulatorV1 bn254CurveParams badCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_029: Wrong statement rejected" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEE 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_030: Wrong narrow claim header tag rejected" (fun () =>
      let badHdrs := match bnCfg.headers with
        | .cons h t => ClaimHeaderList.cons { h with tag := h.tag + 1 } t
        | .nil => .nil
      (verifyAccumulatorV1 bn254CurveParams { bnCfg with headers := badHdrs } bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_031: Trailing byte rejected on policy, claims, proof, and key" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788
        (byteAppend bnPolBytes (.cons 0 .nil)) bnClaimsBytes bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_032: Trailing byte rejected on policy, claims, proof, and key" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788
        bnPolBytes (byteAppend bnClaimsBytes (.cons 0 .nil)) bnProofBytes).ok == 0
  )
  LSpec.itCheck "guard_033: Trailing byte rejected on policy, claims, proof, and key" (fun () =>
      (verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788
        bnPolBytes bnClaimsBytes (byteAppend bnProofBytes (.cons 0 .nil))).ok == 0
  )
  LSpec.itCheck "guard_034: Trailing byte rejected on policy, claims, proof, and key" (fun () =>
      (readPackedKey bn254CurveParams (byteAppend (encodePackedKey bn254CurveParams bnS2Key) (.cons 0 .nil))).ok == 0
  )
  LSpec.itCheck "guard_035: Tampered quotient opening rejected by `verifyPacked`!" (fun () =>
      let pr := readPackedProof bn254CurveParams bnProofBytes
      let badQo := match pr.proof.quotientOpen with
        | .cons (.cons (.cons q0 r0) r1) r2 =>
          FList3.cons (.cons (.cons (frAdd bn254Fr q0 1) r0) r1) r2
        | other => other
      let badProofBytes := encodePackedProof { pr.proof with quotientOpen := badQo }
      (verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes badProofBytes).ok == 0
  )
  LSpec.itCheck "guard_036: Tampered SHPLONK opening witness `W1` fails pairing check `A + τ·B ≠ O` " (fun () =>
      let pr := readPackedProof bn254CurveParams bnProofBytes
      let badW1Pt := g1Add bn254CurveParams pr.proof.w1.point (g1Gen bn254CurveParams)
      let badW1 : PackedWitness := { point := badW1Pt, rawBytes := g1ToBytes bn254CurveParams badW1Pt }
      let badProofBytes := encodePackedProof { pr.proof with w1 := badW1 }
      let res := verifyAccumulatorV1 bn254CurveParams bnCfg bnS2Key
        0x0123456789ABCDEF 0x1122334455667788 bnPolBytes bnClaimsBytes badProofBytes
      res.ok == 1 && pairingHoldsInExponent bn254CurveParams 77777 res.a res.b == false
  )
  LSpec.itCheck "guard_037: Tampered SHPLONK opening witness `W1` fails pairing check `A + τ·B ≠ O` " (fun () =>
      let blsPolBytes := bls12381Run.2.2.2.1
      let blsClaimsBytes := bls12381Run.2.2.2.2.1
      let blsProofBytes := bls12381Run.2.2.2.2.2.1
      let blsS2Key := bls12381Run.2.2.2.2.2.2.1
      let blsCfg := bls12381Run.2.2.2.2.2.2.2
      let pr := readPackedProof bls12381CurveParams blsProofBytes
      let badW2Pt := g1Add bls12381CurveParams pr.proof.w2.point (g1Gen bls12381CurveParams)
      let badW2 : PackedWitness := { point := badW2Pt, rawBytes := g1ToBytes bls12381CurveParams badW2Pt }
      let badProofBytes := encodePackedProof { pr.proof with w2 := badW2 }
      let res := verifyAccumulatorV1 bls12381CurveParams blsCfg blsS2Key
        0x0123456789ABCDEF 0x1122334455667788 blsPolBytes blsClaimsBytes badProofBytes
      res.ok == 1 && pairingHoldsInExponent bls12381CurveParams 88888 res.a res.b == false
  )
  LSpec.itCheck "guard_038: Stage-1 `stepV1` tampering: wrong stage (`stage = 2`), unauthorized key " (fun () =>
      let anchors := natToLeBytes 128 0x5A3C1E79
      let (_, stmt) := statementFromLimbs 0x0123456789ABCDEF 0x1122334455667788
      let s1ClaimRow := mkStage1Claim 3 stmt
      let s1Key := buildRealKey bn254CurveParams 77777 anchors s1ClaimRow
      let s1KeyDig := blake3HashWords (encodePackedKey bn254CurveParams s1Key)
      let s1ClaimsBytes := encodeClaims (.cons s1ClaimRow .nil)
      let s1ProofBytes := proveRealKey bn254CurveParams 77777 s1Key (.cons s1ClaimRow .nil)
      let badDig : DigestWords := { s1KeyDig with d7 := s1KeyDig.d7 + 1 }
      (stepV1 bn254CurveParams s1Key s1KeyDig bnCfg.policyDigest 2 stmt
        bnPolBytes s1ClaimsBytes s1ProofBytes).ok == 0 &&
      (stepV1 bn254CurveParams s1Key badDig bnCfg.policyDigest 1 stmt
        bnPolBytes s1ClaimsBytes s1ProofBytes).ok == 0
  )
  LSpec.itCheck "guard_039: 4. Shared-fixed-slot (`PackedFixed.shared`, 2 circuits sharing 1 fixed s" (fun () =>
      let c := bn254CurveParams
      let anchors := natToLeBytes 128 42
      let circ := buildRealCircuit (.cons 99 .nil)
      let fixedComm := mkPackedCommitment c (.cons { log := 1, width := 1, hasNext := 0 } .nil)
        (.cons (g1Gen c) .nil)
      let circuits : CircuitList := .cons circ (.cons circ .nil)
      let fixed : PackedFixed := .shared fixedComm (.cons 1 (.cons 1 .nil))
      let sharedKey : PackedKey :=
        { seed := bindPackedSeed c (.cons 1 .nil) circuits fixed
          maxLog := 2, budget := 2, generator := g1Gen c, anchors
          circuits, fixed }
      let raw := encodePackedKey c sharedKey
      let pk := readPackedKey c raw
      pk.ok == 1 && pk.key.fixed == sharedKey.fixed
  )
  LSpec.itCheck "guard_040: 4b. Key-binding transcript seed & BLS12-381 prime-order G1 subgroup reje" (fun () =>
      let pr := readPackedProof bn254CurveParams bnProofBytes
      let pc := readClaims bn254CurveParams bnClaimsBytes
      let unboundKey : PackedKey := { bnS2Key with seed := .cons 105 (.cons 120 (.cons 50 .nil)) }
      let badFixedComm := mkPackedCommitment bn254CurveParams
        (.cons { log := 1, width := 1, hasNext := 0 } .nil) (.cons (g1Gen bn254CurveParams) .nil)
      let mutFixedKey : PackedKey := { bnS2Key with fixed := .some badFixedComm }
      let mutCircs := match bnS2Key.circuits with
        | .cons c0 rest =>
          let rec bumpFirstConst : NodeList → NodeList
            | .nil => .nil
            | .cons (.const v) ns => .cons (.const (v + 1)) ns
            | .cons nd ns => .cons nd (bumpFirstConst ns)
          CircuitList.cons { c0 with nodes := bumpFirstConst c0.nodes } rest
        | .nil => .nil
      let mutConstKey : PackedKey := { bnS2Key with circuits := mutCircs }
      let infGenKey : PackedKey := { bnS2Key with generator := g1Inf }
      (verifyPacked bn254CurveParams bnS2Key pr.proof pc.claims).ok == 1 &&
        (verifyPacked bn254CurveParams unboundKey pr.proof pc.claims).ok == 0 &&
        (verifyPacked bn254CurveParams mutFixedKey pr.proof pc.claims).ok == 0 &&
        (verifyPacked bn254CurveParams mutConstKey pr.proof pc.claims).ok == 0 &&
        (verifyPacked bn254CurveParams infGenKey pr.proof pc.claims).ok == 0
  )
  LSpec.itCheck "guard_041: 4b. Key-binding transcript seed & BLS12-381 prime-order G1 subgroup reje" (fun () =>
      let blsClaimsBytes := bls12381Run.2.2.2.2.1
      let blsProofBytes := bls12381Run.2.2.2.2.2.1
      let blsS2Key := bls12381Run.2.2.2.2.2.2.1
      let pr := readPackedProof bls12381CurveParams blsProofBytes
      let pc := readClaims bls12381CurveParams blsClaimsBytes
      let torsionW1 : PackedWitness :=
        { point := blsTorsionPoint, rawBytes := g1ToBytes bls12381CurveParams blsTorsionPoint }
      let torsionProof := { pr.proof with w1 := torsionW1 }
      let torsionProofBytes := encodePackedProof torsionProof
      let torsionKey := { blsS2Key with generator := blsTorsionPoint }
      (readPackedProof bls12381CurveParams torsionProofBytes).ok == 0 &&
        (verifyPacked bls12381CurveParams blsS2Key torsionProof pc.claims).ok == 0 &&
        (verifyPacked bls12381CurveParams torsionKey pr.proof pc.claims).ok == 0
  )
  LSpec.itCheck "guard_042: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryAlgebraStaticBN254 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_043: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryAlgebraStaticBN254 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_044: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryAlgebraStaticBN254 1 11 42 11215 == 0
  )
  LSpec.itCheck "guard_045: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryAlgebraStaticBLS12381 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_046: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryAlgebraStaticBLS12381 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_047: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryNarrowStepBN254 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_048: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryNarrowStepBN254 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_049: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryNarrowStepBLS12381 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_050: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryNarrowStepBLS12381 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_051: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    (entryFinalTerminalBN254 7 11 42 11215).a.isInf == 0
  )
  LSpec.itCheck "guard_052: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    (entryFinalTerminalBN254 7 11 42 11216).a.isInf == 1
  )
  LSpec.itCheck "guard_053: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    (entryFinalTerminalBLS12381 7 11 42 11215).a.isInf == 0
  )
  LSpec.itCheck "guard_054: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    (entryFinalTerminalBLS12381 7 11 42 11216).a.isInf == 1
  )
  LSpec.itCheck "guard_055: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryGoldilocksSmoke 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_056: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryGoldilocksSmoke 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_057: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryGoldilocksSmoke 7 12 42 11215 == 0
  )
  LSpec.itCheck "guard_058: 5. Live-exportable dual-curve & Goldilocks entrypoints `#guard` self-che" (fun () =>
    entryGoldilocksSmoke 7 11 43 11215 == 0
  )

end PackedSection

def suite : LSpec.Spec := LSpec.describe "Kzg" do
  WireSection.suite
  PackedSection.suite

end IxCCAiurTests.KzgTests

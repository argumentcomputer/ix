import LSpec
import IxCCAiur.Examples.CurveOpsPure
import IxCCAiur.Examples.MultiStarkV6Pure
import IxCCAiur.Examples.FriPure
import IxCCAiur.Examples.KzgAlgebraPure
import IxCCAiur.Examples.StructuredEntry
import IxCCAiur.Examples.RecursiveGoldilocks
import IxCCAiur.Examples.MmcsPure

/-! # Compiled LSpec Suite for `IxCCAiur.Examples` Pure Crypto, STARK, FRI, KZG, MMCS & StructuredEntry

Migrated verbatim from inline `#guard` assertions across 7 `IxCCAiur/Examples` modules. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.ExamplesTests

namespace CurveOpsPureSection
open CurveOpsPure

/-! ## Pure Lean Self-Checks (`#guard`): BN254 `G1`, BLS12-381 `G1`, `F₄`, Toy Curve, Limbs -/

-- 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn254Fr`)
private def bn254G : G1Point := g1Gen bn254Curve
private def bn254_2G : G1Point := g1AddAffine bn254Curve bn254G bn254G
private def bn254_3G : G1Point := g1AddAffine bn254Curve bn254_2G bn254G


-- 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `bls12381Fr`)
private def blsG : G1Point := g1Gen bls12381Curve
private def bls_2G : G1Point := g1AddAffine bls12381Curve blsG blsG
private def bls_3G : G1Point := g1AddAffine bls12381Curve bls_2G blsG


-- 3. Limb-packed round-trips on BN254 (`4×80b` & `4×64b`) and BLS12-381 (`5×80b` & `6×64b`)
--    for generator `G`, `2G`, and `3G` coordinates


-- 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `(1, 2)`)
private def f4G : G1Point := g1Gen f4Curve
private def f4_2G : G1Point := g1AddAffine f4Curve f4G f4G
private def f4_3G : G1Point := g1AddAffine f4Curve f4_2G f4G


-- 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STARK entrypoint `g1AddEntry`
private def toyG : G1Point := g1Gen toyCurve
private def toy_2G : G1Point := g1AddAffine toyCurve toyG toyG
private def toy_3G : G1Point := g1AddAffine toyCurve toy_2G toyG
private def toy_4G : G1Point := g1AddAffine toyCurve toy_3G toyG
private def toy_5G : G1Point := g1AddAffine toyCurve toy_4G toyG


-- `g1AddEntry` positive & negative checks (valid chord, doubling, commutativity vs tampered/off-curve)

def suite : LSpec.Spec := LSpec.describe "Examples.CurveOpsPure" do
  LSpec.itCheck "guard_001: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    bn254Fp < maxFieldModulus
  )
  LSpec.itCheck "guard_002: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1OnCurve bn254Curve bn254G == true
  )
  LSpec.itCheck "guard_003: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1OnCurve bn254Curve bn254_2G == true
  )
  LSpec.itCheck "guard_004: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1OnCurve bn254Curve bn254_3G == true
  )
  LSpec.itCheck "guard_005: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
         bn254_2G ==
    { x := 1368015179489954701390400359078579693043519447331113978918064868415326638035
      y := 9918110051302171585080402603319702774565515993150576347155970296011118125764
      isInf := 0 }
  )
  LSpec.itCheck "guard_006: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
         bn254_3G ==
    { x := 3353031288059533942658390886683067124040920775575537747144343083137631628272
      y := 19321533766552368860946552437480515441416830039777911637913418824951667761761
      isInf := 0 }
  )
  LSpec.itCheck "guard_007: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1AddAffine bn254Curve bn254G bn254_2G == bn254_3G
  )
  LSpec.itCheck "guard_008: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1AddAffine bn254Curve bn254_2G (g1Neg bn254Curve bn254_2G) == g1Inf
  )
  LSpec.itCheck "guard_009: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1AddAffine bn254Curve g1Inf bn254_2G == bn254_2G
  )
  LSpec.itCheck "guard_010: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1AddAffine bn254Curve bn254_2G g1Inf == bn254_2G
  )
  LSpec.itCheck "guard_011: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1ScalarMul bn254Curve 3 bn254G == bn254_3G
  )
  LSpec.itCheck "guard_012: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    g1ScalarMul bn254Curve bn254Fr bn254G == g1Inf
  )
  LSpec.itCheck "guard_013: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    fqInvMod.check bn254Fp bn254_2G.x (fqInvMod bn254Fp bn254_2G.x) == true
  )
  LSpec.itCheck "guard_014: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    fqMulMod.check bn254Fp bn254_2G.x bn254_3G.y (fqMulMod bn254Fp bn254_2G.x bn254_3G.y) == true
  )
  LSpec.itCheck "guard_015: 1. BN254 `G1` (`y² = x³ + 3 mod bn254Fp`, generator `(1, 2)`, order `bn2" (fun () =>
    fqMulDivModCheck bn254Fp bn254_2G.x bn254_3G.y (fqMulDivMod bn254Fp bn254_2G.x bn254_3G.y) == true
  )
  LSpec.itCheck "guard_016: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    bls12381Fp < maxFieldModulus
  )
  LSpec.itCheck "guard_017: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1OnCurve bls12381Curve blsG == true
  )
  LSpec.itCheck "guard_018: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1OnCurve bls12381Curve bls_2G == true
  )
  LSpec.itCheck "guard_019: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1OnCurve bls12381Curve bls_3G == true
  )
  LSpec.itCheck "guard_020: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
         bls_2G ==
    { x := 838589206289216005799424730305866328161735431124665289961769162861615689790485775997575391185127590486775437397838
      y := 3450209970729243429733164009999191867485184320918914219895632678707687208996709678363578245114137957452475385814312
      isInf := 0 }
  )
  LSpec.itCheck "guard_021: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
         bls_3G ==
    { x := 1527649530533633684281386512094328299672026648504329745640827351945739272160755686119065091946435084697047221031460
      y := 487897572011753812113448064805964756454529228648704488481988876974355015977479905373670519228592356747638779818193
      isInf := 0 }
  )
  LSpec.itCheck "guard_022: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1AddAffine bls12381Curve blsG bls_2G == bls_3G
  )
  LSpec.itCheck "guard_023: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1AddAffine bls12381Curve bls_2G (g1Neg bls12381Curve bls_2G) == g1Inf
  )
  LSpec.itCheck "guard_024: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1AddAffine bls12381Curve g1Inf bls_2G == bls_2G
  )
  LSpec.itCheck "guard_025: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1AddAffine bls12381Curve bls_2G g1Inf == bls_2G
  )
  LSpec.itCheck "guard_026: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1ScalarMul bls12381Curve 3 blsG == bls_3G
  )
  LSpec.itCheck "guard_027: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    g1ScalarMul bls12381Curve bls12381Fr blsG == g1Inf
  )
  LSpec.itCheck "guard_028: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    fqInvMod.check bls12381Fp blsG.x (fqInvMod bls12381Fp blsG.x) == true
  )
  LSpec.itCheck "guard_029: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    fqMulMod.check bls12381Fp blsG.x bls_2G.y (fqMulMod bls12381Fp blsG.x bls_2G.y) == true
  )
  LSpec.itCheck "guard_030: 2. BLS12-381 `G1` (`y² = x³ + 4 mod bls12381Fp`, IETF generator, order `" (fun () =>
    fqMulDivModCheck bls12381Fp blsG.x bls_2G.y (fqMulDivMod bls12381Fp blsG.x bls_2G.y) == true
  )
  LSpec.itCheck "guard_031: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254G.x) == bn254G.x && limb4CanonicalBN254 (toLimb4 bn254G.x)
  )
  LSpec.itCheck "guard_032: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254G.y) == bn254G.y && limb4CanonicalBN254 (toLimb4 bn254G.y)
  )
  LSpec.itCheck "guard_033: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254_2G.x) == bn254_2G.x && limb4CanonicalBN254 (toLimb4 bn254_2G.x)
  )
  LSpec.itCheck "guard_034: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254_2G.y) == bn254_2G.y && limb4CanonicalBN254 (toLimb4 bn254_2G.y)
  )
  LSpec.itCheck "guard_035: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254_3G.x) == bn254_3G.x && limb4CanonicalBN254 (toLimb4 bn254_3G.x)
  )
  LSpec.itCheck "guard_036: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4 (toLimb4 bn254_3G.y) == bn254_3G.y && limb4CanonicalBN254 (toLimb4 bn254_3G.y)
  )
  LSpec.itCheck "guard_037: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4U64 (toLimb4U64 bn254_2G.x) == bn254_2G.x
  )
  LSpec.itCheck "guard_038: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb4U64 (toLimb4U64 bn254_3G.y) == bn254_3G.y
  )
  LSpec.itCheck "guard_039: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 blsG.x) == blsG.x && limb5CanonicalBLS12381 (toLimb5 blsG.x)
  )
  LSpec.itCheck "guard_040: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 blsG.y) == blsG.y && limb5CanonicalBLS12381 (toLimb5 blsG.y)
  )
  LSpec.itCheck "guard_041: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 bls_2G.x) == bls_2G.x && limb5CanonicalBLS12381 (toLimb5 bls_2G.x)
  )
  LSpec.itCheck "guard_042: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 bls_2G.y) == bls_2G.y && limb5CanonicalBLS12381 (toLimb5 bls_2G.y)
  )
  LSpec.itCheck "guard_043: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 bls_3G.x) == bls_3G.x && limb5CanonicalBLS12381 (toLimb5 bls_3G.x)
  )
  LSpec.itCheck "guard_044: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb5 (toLimb5 bls_3G.y) == bls_3G.y && limb5CanonicalBLS12381 (toLimb5 bls_3G.y)
  )
  LSpec.itCheck "guard_045: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb6U64 (toLimb6U64 blsG.x) == blsG.x
  )
  LSpec.itCheck "guard_046: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb6U64 (toLimb6U64 bls_2G.x) == bls_2G.x
  )
  LSpec.itCheck "guard_047: for generator `G`, `2G`, and `3G` coordinates" (fun () =>
    ofLimb6U64 (toLimb6U64 bls_3G.y) == bls_3G.y
  )
  LSpec.itCheck "guard_048: 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `" (fun () =>
    g1OnCurve f4Curve f4G == true
  )
  LSpec.itCheck "guard_049: 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `" (fun () =>
    f4_2G == { x := 28671, y := 11264, isInf := 0 }
  )
  LSpec.itCheck "guard_050: 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `" (fun () =>
    f4_3G == { x := 17495, y := 40705, isInf := 0 }
  )
  LSpec.itCheck "guard_051: 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `" (fun () =>
    g1AddAffine f4Curve f4G f4_2G == f4_3G
  )
  LSpec.itCheck "guard_052: 4. Fermat prime `F₄ = 65537` curve (`y² = x³ + 3 mod 65537`, generator `" (fun () =>
    g1AddAffine f4Curve f4_2G (g1Neg f4Curve f4_2G) == g1Inf
  )
  LSpec.itCheck "guard_053: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    g1OnCurve toyCurve toyG == true
  )
  LSpec.itCheck "guard_054: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    toy_2G == { x := 68, y := 74, isInf := 0 }
  )
  LSpec.itCheck "guard_055: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    toy_3G == { x := 26, y := 45, isInf := 0 }
  )
  LSpec.itCheck "guard_056: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    toy_4G == { x := 65, y := 98, isInf := 0 }
  )
  LSpec.itCheck "guard_057: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    toy_5G == { x := 12, y := 32, isInf := 0 }
  )
  LSpec.itCheck "guard_058: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    g1AddAffine toyCurve toyG toy_2G == toy_3G
  )
  LSpec.itCheck "guard_059: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
         g1AddAffine toyCurve (g1AddAffine toyCurve toyG toy_2G) toy_2G ==
    g1AddAffine toyCurve toyG (g1AddAffine toyCurve toy_2G toy_2G)
  )
  LSpec.itCheck "guard_060: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    g1AddAffine toyCurve toy_2G (g1Neg toyCurve toy_2G) == g1Inf
  )
  LSpec.itCheck "guard_061: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    g1ScalarMul toyCurve toyOrder toyG == g1Inf
  )
  LSpec.itCheck "guard_062: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    fqInvModToy.check 37 (fqInvModToy 37) == true
  )
  LSpec.itCheck "guard_063: 5. Toy prime curve (`p = 101`, `b = 3`, `G = (1, 2)`, order `17`) & STAR" (fun () =>
    fqDivModToy.check 45 37 (fqDivModToy 45 37) == true
  )
  LSpec.itCheck "guard_064: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 2 68 74 26 45 == 1
  )
  LSpec.itCheck "guard_065: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 2 1 2 68 74 == 1
  )
  LSpec.itCheck "guard_066: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 68 74 1 2 26 45 == 1
  )
  LSpec.itCheck "guard_067: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 26 45 68 74 12 32 == 1
  )
  LSpec.itCheck "guard_068: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 2 68 74 27 45 == 0
  )
  LSpec.itCheck "guard_069: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 2 68 74 26 46 == 0
  )
  LSpec.itCheck "guard_070: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 3 68 74 26 45 == 0
  )
  LSpec.itCheck "guard_071: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 1 2 68 75 26 45 == 0
  )
  LSpec.itCheck "guard_072: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 102 2 68 74 26 45 == 0
  )
  LSpec.itCheck "guard_073: `g1AddEntry` positive & negative checks (valid chord, doubling, commutat" (fun () =>
    g1AddEntry 68 74 68 27 0 0 == 0
  )

end CurveOpsPureSection

namespace MultiStarkV6PureSection
open MultiStarkV6Pure

/-! ## Section 9: Comprehensive Pure-Lean Self-Checks (`#guard`) -/

-- 1. Official BLAKE3("") test vector & ALL THREE Protocol `v6` `derive_key_context` CVs
private def zeroBlock16 : Block16 :=
  { m0 := 0, m1 := 0, m2 := 0, m3 := 0, m4 := 0, m5 := 0, m6 := 0, m7 := 0
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def officialEmptyBlake3 : Digest32 :=
  { w0 := 0xb94913af, w1 := 0xa6a1f9f5, w2 := 0xea4d40a0, w3 := 0x49c9dc36
    w4 := 0xc925cb9b, w5 := 0xb712c1ad, w6 := 0xca939acc, w7 := 0x62321fe4 }

private def v6LeafCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x6d2f3676
    m4 := 0x6c6b7265, m5 := 0x656c2f65, m6 := 0x00006661, m7 := 0
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def v6CompressCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x6d2f3676
    m4 := 0x6c6b7265, m5 := 0x6f632f65, m6 := 0x6572706d, m7 := 0x00007373
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def v6TranscriptCtxBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x742f3676
    m4 := 0x736e6172, m5 := 0x70697263, m6 := 0x61622f74, m7 := 0x00686374
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }


-- 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3Inv257`)
private def toyElemA : Fp3 := { c0 := 19, c1 := 37, c2 := 53 }

-- 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across ALL 4 pillars

-- Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap, evalX0, FRI round-1 sibling)
private def validCompact : V6CompactProof := mkCompactProof 4 11 188 42 30 71 21

-- 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across ALL 4 pillars

-- Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap, evalX0, FRI round-1 sibling)
private def validBlake3 : V6Blake3Proof := mkBlake3Proof 1 11 26 42 13 71 154

-- 5. Real Protocol `v6` Goldilocks $p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$ checks across
--    `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and multi-arity FRI (`verifyFriQuery`)
private def glA : Fp3 := { c0 := 1234567890123456789, c1 := 9876543210987654321, c2 := 4242424242424242424 }
private def glB : Fp3 := { c0 := 1111111111111111111, c1 := 2222222222222222222, c2 := 3333333333333333333 }


private def glPoly4 : Fp3List :=
  .cons { c0 := 3, c1 := 5, c2 := 2 }
  (.cons { c0 := 10, c1 := 16, c2 := 15 }
  (.cons { c0 := 17, c1 := 27, c2 := 28 }
  (.cons { c0 := 24, c1 := 38, c2 := 41 } .nil)))

private def glParentBits : BitList := .cons 1 (.cons 1 .nil)
private def glBeta : Fp3 := { c0 := 17, c1 := 29, c2 := 43 }


private def glAirFrame (q0Delta : Nat) : AirFrameInput :=
  { nodes := sampleAirNodes
    roots := sampleAirRoots
    lookups := sampleLookups
    groupSize := 2
    maxDepth := 5
    log := 3
    genMax := goldilocksGen32
    maxLog := 32
    main := .cons 11 (.cons 23 .nil)
    mainNext := .cons 29 (.cons 31 .nil)
    fixed := .cons 13 (.cons 17 .nil)
    fixedNext := .cons 19 (.cons 21 .nil)
    stage2 := .cons 42 (.cons 55 .nil)
    stage2Next := .cons 61 (.cons 73 .nil)
    quotientOpen := .cons (addMod goldilocksPrime 2921308523684807209 q0Delta) (.cons 42 .nil)
    pub0 := 777
    beta := 111
    gamma := 222
    alpha := 333
    zeta := 123456789
    acc := 77
    nextAcc := 99 }


private def glFriTest (tamperFinal : Nat) : Nat :=
  let fp := goldilocksFriParams
  let p := fp.p
  let qBits := bitsOf4 11
  let x0 := expByBits p (twoAdicGen fp 4) (bitListRev qBits .nil)
  let zeta : Fp3 := { c0 := 19, c1 := 37, c2 := 53 }
  let evalZeta : Fp3 := { c0 := 11, c1 := 2921308523684807209, c2 := 42 }
  let evalX0 : Fp3 := { c0 := 1234567890123, c1 := 9876543210987, c2 := 4242424242424 }
  let initFolded := deepQuotient p zeta x0 evalZeta evalX0
  let r0 : FriRound :=
    { logArity := 2
      beta := { c0 := 17, c1 := 29, c2 := 43 }
      sibs :=
        .cons { c0 := 111, c1 := 222, c2 := 333 }
        (.cons { c0 := 444, c1 := 555, c2 := 666 }
        (.cons { c0 := 777, c1 := 888, c2 := 999 } .nil))
      hasRollin := 1
      rollin := { c0 := 1001, c1 := 2002, c2 := 3003 } }
  let r1 : FriRound :=
    { logArity := 1
      beta := { c0 := 31, c1 := 47, c2 := 59 }
      sibs := .cons { c0 := 13579, c1 := 24680, c2 := 97531 } .nil
      hasRollin := 0
      rollin := fp3Zero }
  let finalCoeffs : Fp3List :=
    .cons { c0 := addMod p 5898465325124117256 tamperFinal
            c1 := 1087034718983181511
            c2 := 12973924308681512844 }
    (.cons { c0 := 55555, c1 := 66666, c2 := 77777 } .nil)
  verifyFriQuery fp initFolded qBits 4 1 (.cons r0 (.cons r1 .nil)) finalCoeffs

def suite : LSpec.Spec := LSpec.describe "Examples.MultiStarkV6Pure" do
  LSpec.itCheck "guard_001: 1. Official BLAKE3('') test vector & ALL THREE Protocol `v6` `derive_key" (fun () =>
    blake3CompressInit blake3IV zeroBlock16 0 11 == officialEmptyBlake3
  )
  LSpec.itCheck "guard_002: 1. Official BLAKE3('') test vector & ALL THREE Protocol `v6` `derive_key" (fun () =>
    blake3CompressInit blake3IV v6LeafCtxBlock 26 43 == v6MerkleLeafCv
  )
  LSpec.itCheck "guard_003: 1. Official BLAKE3('') test vector & ALL THREE Protocol `v6` `derive_key" (fun () =>
    blake3CompressInit blake3IV v6CompressCtxBlock 30 43 == v6MerkleCompressCv
  )
  LSpec.itCheck "guard_004: 1. Official BLAKE3('') test vector & ALL THREE Protocol `v6` `derive_key" (fun () =>
    blake3CompressInit blake3IV v6TranscriptCtxBlock 31 43 == v6TranscriptBatchCv
  )
  LSpec.itCheck "guard_005: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fInvMod.check toyPrime 42 (fInvMod toyPrime 42) == true
  )
  LSpec.itCheck "guard_006: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fInv257.check 42 (fInv257 42) == true
  )
  LSpec.itCheck "guard_007: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fInv257.check 0 (fInv257 0) == true
  )
  LSpec.itCheck "guard_008: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fp3Inv257.check toyElemA (fp3Inv257 toyElemA) == true
  )
  LSpec.itCheck "guard_009: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fp3Inv257.check fp3Zero (fp3Inv257 fp3Zero) == true
  )
  LSpec.itCheck "guard_010: 2. Kernel-verified Tier-2 `guess` checkers (`fInvMod`, `fInv257`, `fp3In" (fun () =>
    fp3Mul toyPrime toyElemA (fp3Inv257 toyElemA) == fp3One
  )
  LSpec.itCheck "guard_011: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 188 42 30 71 21 == 1
  )
  LSpec.itCheck "guard_012: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 5 11 188 42 30 71 21 == 0   -- tampered public input `pub0` (Pillar 1/2/3/4)
  )
  LSpec.itCheck "guard_013: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 12 188 42 30 71 21 == 0   -- tampered OOD main opening (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_014: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 189 42 30 71 21 == 0   -- tampered OOD quotient opening (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_015: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 188 43 30 71 21 == 0   -- tampered LogUp stage2 accumulator (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_016: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 188 42 31 71 21 == 0   -- tampered MMCS Merkle sibling (Pillar 2)
  )
  LSpec.itCheck "guard_017: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 188 42 30 72 21 == 0   -- tampered FRI round-0 sibling & MMCS leaf (Pillar 2/4)
  )
  LSpec.itCheck "guard_018: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact 4 11 188 42 30 71 22 == 0   -- tampered FRI final polynomial coeff (Pillar 4)
  )
  LSpec.itCheck "guard_019: 3. `entryVerifyV6Compact`: valid acceptance & tampering rejection across" (fun () =>
    entryVerifyV6Compact (4 + 257) 11 188 42 30 71 21 == 0 -- non-canonical input >= 257
  )
  LSpec.itCheck "guard_020: Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap" (fun () =>
    verifyV6Compact validCompact == 1
  )
  LSpec.itCheck "guard_021: Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap" (fun () =>
    verifyV6Compact { validCompact with mainCap := { expectedCompactMainCap with d0 := 1114 } } == 0
  )
  LSpec.itCheck "guard_022: Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap" (fun () =>
    verifyV6Compact { validCompact with quotCap := { expectedCompactQuotCap with d0 := 52 } } == 0
  )
  LSpec.itCheck "guard_023: Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap" (fun () =>
    verifyV6Compact { validCompact with evalX0 := { c0 := 44, c1 := 89, c2 := 137 } } == 0
  )
  LSpec.itCheck "guard_024: Structural tamper checks on `verifyV6Compact` (Merkle root, quotient cap" (fun () =>
    verifyV6Compact { validCompact with friSibs1 := .cons { c0 := 94, c1 := 144, c2 := 215 } .nil } == 0
  )
  LSpec.itCheck "guard_025: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
         expectedBlake3MainCap ==
    mmcsCompress32 expectedBlake3Sib1
      (mmcsCompress32 (mkLeafDigest32 { c0 := 43, c1 := 89, c2 := 137 } { c0 := 71, c1 := 103, c2 := 151 })
        (mkDigest32 13))
  )
  LSpec.itCheck "guard_026: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 26 42 13 71 154 == 1
  )
  LSpec.itCheck "guard_027: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 2 11 26 42 13 71 154 == 0   -- tampered public input `pub0` (Pillar 1/2/3/4)
  )
  LSpec.itCheck "guard_028: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 12 26 42 13 71 154 == 0   -- tampered OOD main opening (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_029: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 27 42 13 71 154 == 0   -- tampered OOD quotient opening (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_030: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 26 43 13 71 154 == 0   -- tampered LogUp stage2 accumulator (Pillar 1/3/4)
  )
  LSpec.itCheck "guard_031: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 26 42 14 71 154 == 0   -- tampered MMCS Merkle sibling (Pillar 2)
  )
  LSpec.itCheck "guard_032: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 26 42 13 72 154 == 0   -- tampered FRI round-0 sibling & MMCS leaf (Pillar 2/4)
  )
  LSpec.itCheck "guard_033: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 26 42 13 71 155 == 0   -- tampered FRI final polynomial coeff (Pillar 4)
  )
  LSpec.itCheck "guard_034: 4. `entryVerifyV6Blake3`: valid acceptance & tampering rejection across " (fun () =>
    entryVerifyV6Blake3 1 11 (26 + 257) 42 13 71 154 == 0 -- non-canonical input >= 257
  )
  LSpec.itCheck "guard_035: Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap," (fun () =>
    verifyV6Blake3 validBlake3 == 1
  )
  LSpec.itCheck "guard_036: Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap," (fun () =>
    verifyV6Blake3 { validBlake3 with mainCap := { expectedBlake3MainCap with w0 := 0x7C22EBC9 } } == 0
  )
  LSpec.itCheck "guard_037: Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap," (fun () =>
    verifyV6Blake3 { validBlake3 with quotCap := mkDigest32 78 } == 0
  )
  LSpec.itCheck "guard_038: Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap," (fun () =>
    verifyV6Blake3 { validBlake3 with evalX0 := { c0 := 44, c1 := 89, c2 := 137 } } == 0
  )
  LSpec.itCheck "guard_039: Structural tamper checks on `verifyV6Blake3` (Merkle root, quotient cap," (fun () =>
    verifyV6Blake3 { validBlake3 with friSibs1 := .cons { c0 := 94, c1 := 144, c2 := 215 } .nil } == 0
  )
  LSpec.itCheck "guard_040: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    fp3Mul goldilocksPrime glA (fp3Inv goldilocksPrime glA) == fp3One
  )
  LSpec.itCheck "guard_041: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    fp3Mul goldilocksPrime glA glB == fp3Mul goldilocksPrime glB glA
  )
  LSpec.itCheck "guard_042: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    mulMod goldilocksPrime (twoAdicGen goldilocksFriParams 2) goldilocksFriParams.w2Inv == 1
  )
  LSpec.itCheck "guard_043: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    mulMod goldilocksPrime 2 goldilocksInv2 == 1
  )
  LSpec.itCheck "guard_044: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    let fp := goldilocksFriParams
    let g := twoAdicGen fp 4
    let s := expByBits fp.p g (bitListRev glParentBits .nil)
    let w := twoAdicGen fp 2
    let sw := mulMod fp.p s w
    let e0 := evalFinalPoly fp.p glPoly4 s
    let e1 := evalFinalPoly fp.p glPoly4 (negMod fp.p s)
    let e2 := evalFinalPoly fp.p glPoly4 sw
    let e3 := evalFinalPoly fp.p glPoly4 (negMod fp.p sw)
    friFold4 fp glParentBits 2 glBeta e0 e1 e2 e3 == evalPolyExt fp.p glPoly4 glBeta
  )
  LSpec.itCheck "guard_045: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    verifyAirQuotient goldilocksPrime (glAirFrame 0) == 1
  )
  LSpec.itCheck "guard_046: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    verifyAirQuotient goldilocksPrime (glAirFrame 1) == 0
  )
  LSpec.itCheck "guard_047: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    glFriTest 0 == 1
  )
  LSpec.itCheck "guard_048: `Fp3` ring/inverse, AIR + LogUp quotient (`verifyAirQuotient`), and mult" (fun () =>
    glFriTest 1 == 0
  )

end MultiStarkV6PureSection

namespace FriPureSection
open FriPure

/-! ## Pure Lean Self-Checks (`#guard`): Goldilocks, `p = 257`, and `p = 998244353` -/

-- 1. Goldilocks `Fp3` ($\mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ring axioms & inverse
private def glA : Fp3 := { c0 := 1234567890123456789, c1 := 9876543210987654321, c2 := 4242424242424242424 }
private def glB : Fp3 := { c0 := 1111111111111111111, c1 := 2222222222222222222, c2 := 3333333333333333333 }
private def glC : Fp3 := { c0 := 1753635133440165772, c1 := 9223372034707292161, c2 := 7 }


-- 2. Goldilocks multi-arity FRI folding (`friFold2`, `friFold4`, `friFold8`, `friFoldArity`)
--    verified directly against polynomial evaluation at `beta`
private def glPoly2 : Fp3List :=
  .cons { c0 := 3, c1 := 5, c2 := 2 } (.cons { c0 := 10, c1 := 16, c2 := 15 } .nil)

private def glPoly4 : Fp3List :=
  .cons { c0 := 3, c1 := 5, c2 := 2 }
  (.cons { c0 := 10, c1 := 16, c2 := 15 }
  (.cons { c0 := 17, c1 := 27, c2 := 28 }
  (.cons { c0 := 24, c1 := 38, c2 := 41 } .nil)))

private def glPoly8 : Fp3List :=
  .cons { c0 := 3, c1 := 5, c2 := 2 }
  (.cons { c0 := 10, c1 := 16, c2 := 15 }
  (.cons { c0 := 17, c1 := 27, c2 := 28 }
  (.cons { c0 := 24, c1 := 38, c2 := 41 }
  (.cons { c0 := 31, c1 := 49, c2 := 54 }
  (.cons { c0 := 38, c1 := 60, c2 := 67 }
  (.cons { c0 := 45, c1 := 71, c2 := 80 }
  (.cons { c0 := 52, c1 := 82, c2 := 93 } .nil)))))))

private def glBetaTest : Fp3 := { c0 := 17, c1 := 29, c2 := 43 }
private def parentBits3 : BitList := .cons 1 (.cons 1 .nil)




-- 3. Full 3-round mixed-arity Goldilocks FRI query (`log_arity = [3, 2, 1]` + DEEP quotient + roll-in + final poly)
private def glQueryTest (tamperEval tamperFinal tamperBeta : Nat) : Nat :=
  let fp := goldilocksFriParams
  let p := fp.p
  let domBits := bitsOf8 173
  let x0 := expByBits p (twoAdicGen fp 8) (bitListRev domBits .nil)
  let zeta : Fp3 := { c0 := 19, c1 := 37, c2 := 53 }
  let evalZeta : Fp3 := { c0 := 13081549493958805761, c1 := 17030695439907425675, c2 := 12744337651521039832 }
  let evalX0 : Fp3 :=
    { c0 := addMod p 17368528072965332137 tamperEval
      c1 := 5164012147910210953
      c2 := 13842612648831983548 }
  let initFolded := deepQuotient p zeta x0 evalZeta evalX0
  let sibs0 : Fp3List :=
    .cons { c0 := 14176127106311549984, c1 := 7902448167918197255, c2 := 16852465880437482554 }
    (.cons { c0 := 4729222952131734773, c1 := 10650544263098136906, c2 := 6494281137944425034 }
    (.cons { c0 := 5457274499486376665, c1 := 8892769979567311815, c2 := 8047060542915656305 }
    (.cons { c0 := 4523530088336357594, c1 := 6659732739698037301, c2 := 14517354050407758484 }
    (.cons { c0 := 8102665624324472298, c1 := 14255853511449305929, c2 := 6018592914879474958 }
    (.cons { c0 := 15084935715861271502, c1 := 3510630872085447983, c2 := 16313489120806084058 }
    (.cons { c0 := 11674901159913919827, c1 := 9493235833840645049, c2 := 18189371016230823641 } .nil))))))
  let r0 : FriRound :=
    { logArity := 3
      beta := { c0 := addMod p 13 tamperBeta, c1 := 29, c2 := 41 }
      sibs := sibs0
      hasRollin := 1
      rollin := { c0 := 15067387877763249821, c1 := 6282808216778127063, c2 := 349287461669388580 } }
  let sibs1 : Fp3List :=
    .cons { c0 := 6064597544929321974, c1 := 8139036044785596674, c2 := 9024291269404874251 }
    (.cons { c0 := 1231512566621219917, c1 := 2530313209841374760, c2 := 13154231748508648358 }
    (.cons { c0 := 10110646275321921411, c1 := 8642357972677344278, c2 := 9060174056637952728 } .nil))
  let r1 : FriRound :=
    { logArity := 2
      beta := { c0 := 17, c1 := 31, c2 := 47 }
      sibs := sibs1
      hasRollin := 0
      rollin := fp3Zero }
  let sibs2 : Fp3List :=
    .cons { c0 := 7524105363992586291, c1 := 8494418821224355348, c2 := 17509429969077471001 } .nil
  let r2 : FriRound :=
    { logArity := 1
      beta := { c0 := 23, c1 := 43, c2 := 59 }
      sibs := sibs2
      hasRollin := 0
      rollin := fp3Zero }
  let rounds : FriRoundList := .cons r0 (.cons r1 (.cons r2 .nil))
  let finalCoeffs : Fp3List :=
    .cons { c0 := addMod p 13665557187114029321 tamperFinal, c1 := 11509263837069962195, c2 := 9653781131652746995 }
    (.cons { c0 := 13901964498164714879, c1 := 11993864364359438531, c2 := 6843636990974372516 } .nil)
  verifyFriQuery fp initFolded domBits 8 2 rounds finalCoeffs


-- 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers, and `entryFriQuery`
private def toyA : Fp3 := { c0 := 19, c1 := 37, c2 := 53 }
private def toyB : Fp3 := { c0 := 101, c1 := 203, c2 := 77 }
private def toyC : Fp3 := { c0 := 250, c1 := 12, c2 := 199 }


-- `entryFriQuery` positive & negative controls (same function, different witnesses):

-- 5. 23-adic NTT prime `p = 998244353` ($X^3 - X - 1$ irreducible) sanity checks
private def nttA : Fp3 := { c0 := 123456, c1 := 789012, c2 := 345678 }

def suite : LSpec.Spec := LSpec.describe "Examples.FriPure" do
  LSpec.itCheck "guard_001: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    goldilocksPrime < maxFriModulus
  )
  LSpec.itCheck "guard_002: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Add goldilocksPrime glA glB == fp3Add goldilocksPrime glB glA
  )
  LSpec.itCheck "guard_003: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Sub goldilocksPrime (fp3Add goldilocksPrime glA glB) glB == glA
  )
  LSpec.itCheck "guard_004: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Add goldilocksPrime glA (fp3Neg goldilocksPrime glA) == fp3Zero
  )
  LSpec.itCheck "guard_005: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Mul goldilocksPrime glA glB == fp3Mul goldilocksPrime glB glA
  )
  LSpec.itCheck "guard_006: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
         fp3Mul goldilocksPrime (fp3Mul goldilocksPrime glA glB) glC ==
    fp3Mul goldilocksPrime glA (fp3Mul goldilocksPrime glB glC)
  )
  LSpec.itCheck "guard_007: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
         fp3Mul goldilocksPrime glA (fp3Add goldilocksPrime glB glC) ==
    fp3Add goldilocksPrime (fp3Mul goldilocksPrime glA glB) (fp3Mul goldilocksPrime glA glC)
  )
  LSpec.itCheck "guard_008: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Mul goldilocksPrime glA fp3One == glA
  )
  LSpec.itCheck "guard_009: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Square goldilocksPrime glA == fp3Mul goldilocksPrime glA glA
  )
  LSpec.itCheck "guard_010: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Scale goldilocksPrime glA 7 == fp3Mul goldilocksPrime glA (fp3OfBase 7)
  )
  LSpec.itCheck "guard_011: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Mul goldilocksPrime glA (fp3Inv goldilocksPrime glA) == fp3One
  )
  LSpec.itCheck "guard_012: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Mul goldilocksPrime glB (fp3Inv goldilocksPrime glB) == fp3One
  )
  LSpec.itCheck "guard_013: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    fp3Mul goldilocksPrime glC (fp3Inv goldilocksPrime glC) == fp3One
  )
  LSpec.itCheck "guard_014: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    twoAdicGen goldilocksFriParams 0 == 1
  )
  LSpec.itCheck "guard_015: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    twoAdicGen goldilocksFriParams 1 == goldilocksPrime - 1
  )
  LSpec.itCheck "guard_016: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    mulMod goldilocksPrime (twoAdicGen goldilocksFriParams 2) goldilocksFriParams.w2Inv == 1
  )
  LSpec.itCheck "guard_017: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    mulMod goldilocksPrime (twoAdicGen goldilocksFriParams 3) goldilocksFriParams.w3Inv == 1
  )
  LSpec.itCheck "guard_018: 1. Goldilocks `Fp3` ($'mathbb{F}_{2^{64}-2^{32}+1}[X]/(X^3 - X - 1)$) ri" (fun () =>
    mulMod goldilocksPrime 2 goldilocksInv2 == 1
  )
  LSpec.itCheck "guard_019: verified directly against polynomial evaluation at `beta`" (fun () =>
    let fp := goldilocksFriParams
    let g := twoAdicGen fp 3
    let s := expByBits fp.p g (bitListRev parentBits3 .nil)
    let e0 := evalFinalPoly fp.p glPoly2 s
    let e1 := evalFinalPoly fp.p glPoly2 (negMod fp.p s)
    friFold2 fp parentBits3 2 glBetaTest e0 e1 == evalPolyExt fp.p glPoly2 glBetaTest &&
    friFoldArity fp 1 parentBits3 2 glBetaTest (.cons e0 (.cons e1 .nil)) ==
      evalPolyExt fp.p glPoly2 glBetaTest
  )
  LSpec.itCheck "guard_020: verified directly against polynomial evaluation at `beta`" (fun () =>
    let fp := goldilocksFriParams
    let g := twoAdicGen fp 4
    let s := expByBits fp.p g (bitListRev parentBits3 .nil)
    let w := twoAdicGen fp 2
    let sw := mulMod fp.p s w
    let e0 := evalFinalPoly fp.p glPoly4 s
    let e1 := evalFinalPoly fp.p glPoly4 (negMod fp.p s)
    let e2 := evalFinalPoly fp.p glPoly4 sw
    let e3 := evalFinalPoly fp.p glPoly4 (negMod fp.p sw)
    friFold4 fp parentBits3 2 glBetaTest e0 e1 e2 e3 == evalPolyExt fp.p glPoly4 glBetaTest &&
    friFoldArity fp 2 parentBits3 2 glBetaTest (.cons e0 (.cons e1 (.cons e2 (.cons e3 .nil)))) ==
      evalPolyExt fp.p glPoly4 glBetaTest
  )
  LSpec.itCheck "guard_021: verified directly against polynomial evaluation at `beta`" (fun () =>
    let fp := goldilocksFriParams
    let g := twoAdicGen fp 5
    let s := expByBits fp.p g (bitListRev parentBits3 .nil)
    let w := twoAdicGen fp 3
    let w2 := mulMod fp.p w w
    let w3 := mulMod fp.p w2 w
    let e0 := evalFinalPoly fp.p glPoly8 s
    let e1 := evalFinalPoly fp.p glPoly8 (negMod fp.p s)
    let e2 := evalFinalPoly fp.p glPoly8 (mulMod fp.p s w2)
    let e3 := evalFinalPoly fp.p glPoly8 (negMod fp.p (mulMod fp.p s w2))
    let e4 := evalFinalPoly fp.p glPoly8 (mulMod fp.p s w)
    let e5 := evalFinalPoly fp.p glPoly8 (negMod fp.p (mulMod fp.p s w))
    let e6 := evalFinalPoly fp.p glPoly8 (mulMod fp.p s w3)
    let e7 := evalFinalPoly fp.p glPoly8 (negMod fp.p (mulMod fp.p s w3))
    friFold8 fp parentBits3 2 glBetaTest e0 e1 e2 e3 e4 e5 e6 e7 == evalPolyExt fp.p glPoly8 glBetaTest &&
    friFoldArity fp 3 parentBits3 2 glBetaTest
      (.cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))) ==
      evalPolyExt fp.p glPoly8 glBetaTest
  )
  LSpec.itCheck "guard_022: 3. Full 3-round mixed-arity Goldilocks FRI query (`log_arity = [3, 2, 1]" (fun () =>
    glQueryTest 0 0 0 == 1
  )
  LSpec.itCheck "guard_023: 3. Full 3-round mixed-arity Goldilocks FRI query (`log_arity = [3, 2, 1]" (fun () =>
    glQueryTest 1 0 0 == 0
  )
  LSpec.itCheck "guard_024: 3. Full 3-round mixed-arity Goldilocks FRI query (`log_arity = [3, 2, 1]" (fun () =>
    glQueryTest 0 1 0 == 0
  )
  LSpec.itCheck "guard_025: 3. Full 3-round mixed-arity Goldilocks FRI query (`log_arity = [3, 2, 1]" (fun () =>
    glQueryTest 0 0 1 == 0
  )
  LSpec.itCheck "guard_026: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3Add toyPrime toyA toyB == fp3Add toyPrime toyB toyA
  )
  LSpec.itCheck "guard_027: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3Mul toyPrime toyA toyB == fp3Mul toyPrime toyB toyA
  )
  LSpec.itCheck "guard_028: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
         fp3Mul toyPrime (fp3Mul toyPrime toyA toyB) toyC ==
    fp3Mul toyPrime toyA (fp3Mul toyPrime toyB toyC)
  )
  LSpec.itCheck "guard_029: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3Square toyPrime toyA == fp3Mul toyPrime toyA toyA
  )
  LSpec.itCheck "guard_030: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3Mul toyPrime toyA (fp3InvToy toyA) == fp3One
  )
  LSpec.itCheck "guard_031: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3Mul toyPrime toyB (fp3InvToy toyB) == fp3One
  )
  LSpec.itCheck "guard_032: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3InvToy.check toyA (fp3InvToy toyA) == true
  )
  LSpec.itCheck "guard_033: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fp3InvToy.check fp3Zero (fp3InvToy fp3Zero) == true
  )
  LSpec.itCheck "guard_034: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fInvToy.check 42 (fInvToy 42) == true
  )
  LSpec.itCheck "guard_035: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    fInvMod.check toyPrime 42 (fInvMod toyPrime 42) == true
  )
  LSpec.itCheck "guard_036: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    mulMod toyPrime (twoAdicGen toyFriParams 2) toyFriParams.w2Inv == 1
  )
  LSpec.itCheck "guard_037: 4. Toy Fermat prime `p = 257` `Fp3` ring axioms, Tier-2 `guess` checkers" (fun () =>
    mulMod toyPrime (twoAdicGen toyFriParams 3) toyFriParams.w3Inv == 1
  )
  LSpec.itCheck "guard_038: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 228 22 153 13 == 1
  )
  LSpec.itCheck "guard_039: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 229 22 153 13 == 0   -- tampered initial query evaluation
  )
  LSpec.itCheck "guard_040: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 228 23 153 13 == 0   -- tampered round-0 sibling evaluation
  )
  LSpec.itCheck "guard_041: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 228 22 154 13 == 0   -- tampered final polynomial coeff
  )
  LSpec.itCheck "guard_042: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 228 22 153 14 == 0   -- tampered round-0 beta challenge
  )
  LSpec.itCheck "guard_043: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 174 228 22 153 13 == 0   -- tampered query index
  )
  LSpec.itCheck "guard_044: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 173 (228 + 257) 22 153 13 == 0 -- non-canonical field coordinate >= 257
  )
  LSpec.itCheck "guard_045: `entryFriQuery` positive & negative controls (same function, different w" (fun () =>
    entryFriQuery 256 228 22 153 13 == 0   -- out-of-range query index >= 256
  )
  LSpec.itCheck "guard_046: 5. 23-adic NTT prime `p = 998244353` ($X^3 - X - 1$ irreducible) sanity " (fun () =>
    fp3Mul ntt23Prime nttA (fp3Inv ntt23Prime nttA) == fp3One
  )
  LSpec.itCheck "guard_047: 5. 23-adic NTT prime `p = 998244353` ($X^3 - X - 1$ irreducible) sanity " (fun () =>
    expPower2 ntt23Prime ntt23Gen23 23 == 1
  )
  LSpec.itCheck "guard_048: 5. 23-adic NTT prime `p = 998244353` ($X^3 - X - 1$ irreducible) sanity " (fun () =>
    expPower2 ntt23Prime ntt23Gen23 22 == ntt23Prime - 1
  )

end FriPureSection

namespace KzgAlgebraPureSection
open KzgAlgebraPure

/-! ## Pure Lean Self-Checks (`#guard`): Small Prime, 28-bit Prime, BN254 `Fr`, BLS12-381 `Fr` -/

-- 1. Entrypoint 1 (`entryEvalFold`): valid witness returns 1; tampered challenge,
--    on-domain challenge, tampered opening, tampered quotient, or non-canonical >= p returns 0.

-- 2. Entrypoint 2 (`entryFullFrame`): valid frame returns 1; tampered challenge,
--    on-domain challenge, tampered main opening, tampered stage2 running sum,
--    tampered quotient, or non-canonical >= p returns 0.

-- 3. Empty-lookup branch of `foldLookups` (`lookups = .nil`) over `p = 65537`.

-- 4. Exact agreement between `fingerprint` and `lookupFingerprint` on evaluated nodes.

-- 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, 25-adic).
private def p28 : Nat := 167772161
private def p28Gen25 : Nat := 243


-- 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `MultiStark/BN/KzgAlgebra.lean`!
private def bn254Fr : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

private def bn254TwoAdicGen28 : Nat :=
  19103219067921713944291392827692070036145651957329286315305642004821462161904


-- 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r - 1) / 2^32) mod r`!
private def bls12381Fr : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

private def bls12381TwoAdicGen32 : Nat :=
  10238227357739495823651030575849232062558860180284477541189508159991286009131

def suite : LSpec.Spec := LSpec.describe "Examples.KzgAlgebraPure" do
  LSpec.itCheck "guard_001: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 7 11 14206 17 == 1
  )
  LSpec.itCheck "guard_002: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 8 11 14206 17 == 0
  )
  LSpec.itCheck "guard_003: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 1 11 14206 17 == 0
  )
  LSpec.itCheck "guard_004: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 256 11 14206 17 == 0
  )
  LSpec.itCheck "guard_005: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 7 12 14206 17 == 0
  )
  LSpec.itCheck "guard_006: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 7 11 14207 17 == 0
  )
  LSpec.itCheck "guard_007: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 7 11 14206 18 == 0
  )
  LSpec.itCheck "guard_008: on-domain challenge, tampered opening, tampered quotient, or non-canonic" (fun () =>
    entryEvalFold 7 11 (14206 + 65537) 17 == 0
  )
  LSpec.itCheck "guard_009: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 7 11 42 11215 == 1
  )
  LSpec.itCheck "guard_010: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 8 11 42 11215 == 0
  )
  LSpec.itCheck "guard_011: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 1 11 42 11215 == 0
  )
  LSpec.itCheck "guard_012: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 256 11 42 11215 == 0
  )
  LSpec.itCheck "guard_013: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 7 12 42 11215 == 0
  )
  LSpec.itCheck "guard_014: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 7 11 43 11215 == 0
  )
  LSpec.itCheck "guard_015: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 7 11 42 11216 == 0
  )
  LSpec.itCheck "guard_016: tampered quotient, or non-canonical >= p returns 0." (fun () =>
    entryFullFrame 7 11 42 (11215 + 65537) == 0
  )
  LSpec.itCheck "guard_017: 3. Empty-lookup branch of `foldLookups` (`lookups = .nil`) over `p = 655" (fun () =>
         verifyFrameDirect 65537 sampleAirNodes sampleAirRoots .nil 2 5 2 4 4
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 24149 .nil) 3 5 13 7 10 20 == 1
  )
  LSpec.itCheck "guard_018: 3. Empty-lookup branch of `foldLookups` (`lookups = .nil`) over `p = 655" (fun () =>
         verifyFrameDirect 65537 sampleAirNodes sampleAirRoots .nil 2 5 2 4 4
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 24150 .nil) 3 5 13 7 10 20 == 0
  )
  LSpec.itCheck "guard_019: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    let ctx : Context :=
      { main := .cons 11 (.cons 23 .nil), mainNext := .cons 29 (.cons 31 .nil)
        fixed := .cons 13 (.cons 17 .nil), fixedNext := .cons 19 (.cons 21 .nil)
        stage2 := .cons 42 (.cons 55 .nil), stage2Next := .cons 61 (.cons 73 .nil)
        pub0 := 3, pub1 := 5, pub2 := 10, pub3 := 20
        first := 400, last := 53585, transition := 263 }
    lookupFingerprint 65537 (.cons 0 (.cons 2 .nil)) sampleAirNodes ctx 5 5 ==
      fingerprint 65537 (.cons 11 (.cons 13 .nil)) 5
  )
  LSpec.itCheck "guard_020: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    isEmptyLookups .nil == 1
  )
  LSpec.itCheck "guard_021: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    isEmptyLookups sampleLookups == 0
  )
  LSpec.itCheck "guard_022: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    lookupLength sampleLookups == 3
  )
  LSpec.itCheck "guard_023: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    polynomial 65537 (.cons 3 (.cons 5 (.cons 7 .nil))) 2 == 3 + 5 * 2 + 7 * 4
  )
  LSpec.itCheck "guard_024: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    addMod 65537 65530 10 == 3
  )
  LSpec.itCheck "guard_025: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    subMod 65537 3 10 == 65530
  )
  LSpec.itCheck "guard_026: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    negMod 65537 0 == 0
  )
  LSpec.itCheck "guard_027: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    negMod 65537 5 == 65532
  )
  LSpec.itCheck "guard_028: 4. Exact agreement between `fingerprint` and `lookupFingerprint` on eval" (fun () =>
    mulMod 65537 256 65281 == 1
  )
  LSpec.itCheck "guard_029: 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, " (fun () =>
    expPower2 p28 p28Gen25 25 == 1
  )
  LSpec.itCheck "guard_030: 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, " (fun () =>
    expPower2 p28 p28Gen25 24 == p28 - 1
  )
  LSpec.itCheck "guard_031: 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, " (fun () =>
         verifyFrameDirect p28 sampleAirNodes sampleAirRoots sampleLookups 2 5 3 p28Gen25 25
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 62671760 (.cons 42 .nil)) 111 222 333 123456789 77 99 == 1
  )
  LSpec.itCheck "guard_032: 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, " (fun () =>
         verifyFrameDirect p28 sampleAirNodes sampleAirRoots sampleLookups 2 5 3 p28Gen25 25
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 62671761 (.cons 42 .nil)) 111 222 333 123456789 77 99 == 0
  )
  LSpec.itCheck "guard_033: 5. 28-bit NTT prime `p = 167772161 = 5 * 2^25 + 1` (`(p - 1)^2 < 2^56`, " (fun () =>
         claimsAccumulator p28
    (.cons (.cons 11 (.cons 13 .nil)) (.cons (.cons 29 (.cons 19 .nil)) .nil)) 111 222 == 78889518
  )
  LSpec.itCheck "guard_034: 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `Mult" (fun () =>
    twoAdicGen bn254Fr bn254TwoAdicGen28 28 0 == 1
  )
  LSpec.itCheck "guard_035: 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `Mult" (fun () =>
    twoAdicGen bn254Fr bn254TwoAdicGen28 28 1 == bn254Fr - 1
  )
  LSpec.itCheck "guard_036: 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `Mult" (fun () =>
         verifyFrameDirect bn254Fr sampleAirNodes sampleAirRoots sampleLookups 2 5 3 bn254TwoAdicGen28 28
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 19178980027282371858735728425478441444252595536923897929835332410646997469797 (.cons 42 .nil))
    111 222 333 123456789 77 99 == 1
  )
  LSpec.itCheck "guard_037: 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `Mult" (fun () =>
         verifyFrameDirect bn254Fr sampleAirNodes sampleAirRoots sampleLookups 2 5 3 bn254TwoAdicGen28 28
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 19178980027282371858735728425478441444252595536923897929835332410646997469798 (.cons 42 .nil))
    111 222 333 123456789 77 99 == 0
  )
  LSpec.itCheck "guard_038: 6. Real BN254 scalar field `Fr` with exact `two_adic_gen(28)` from `Mult" (fun () =>
         claimsAccumulator bn254Fr
    (.cons (.cons 11 (.cons 13 .nil)) (.cons (.cons 29 (.cons 19 .nil)) .nil)) 111 222 ==
    11581653804616111110795461136109183399335258384890232915413316423843931226819
  )
  LSpec.itCheck "guard_039: 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r " (fun () =>
    twoAdicGen bls12381Fr bls12381TwoAdicGen32 32 0 == 1
  )
  LSpec.itCheck "guard_040: 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r " (fun () =>
    twoAdicGen bls12381Fr bls12381TwoAdicGen32 32 1 == bls12381Fr - 1
  )
  LSpec.itCheck "guard_041: 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r " (fun () =>
         verifyFrameDirect bls12381Fr sampleAirNodes sampleAirRoots sampleLookups 2 5 3 bls12381TwoAdicGen32 32
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 48830519577227491529239292953252347222655331472926284386474825284086568434183 (.cons 42 .nil))
    111 222 333 123456789 77 99 == 1
  )
  LSpec.itCheck "guard_042: 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r " (fun () =>
         verifyFrameDirect bls12381Fr sampleAirNodes sampleAirRoots sampleLookups 2 5 3 bls12381TwoAdicGen32 32
    (.cons 11 (.cons 23 .nil)) (.cons 29 (.cons 31 .nil))
    (.cons 13 (.cons 17 .nil)) (.cons 19 (.cons 21 .nil))
    (.cons 42 (.cons 55 .nil)) (.cons 61 (.cons 73 .nil))
    (.cons 48830519577227491529239292953252347222655331472926284386474825284086568434184 (.cons 42 .nil))
    111 222 333 123456789 77 99 == 0
  )
  LSpec.itCheck "guard_043: 7. Real BLS12-381 scalar field `Fr` with exact 32-adic generator `7^((r " (fun () =>
         claimsAccumulator bls12381Fr
    (.cons (.cons 11 (.cons 13 .nil)) (.cons (.cons 29 (.cons 19 .nil)) .nil)) 111 222 ==
    38908447036158770819810509373375310631497472675848750207504765988776630613722
  )

end KzgAlgebraPureSection

namespace StructuredEntrySection
open IxCC IxCC.AiurBackend
open IxCC.Fir (Program)
open IxCC.AiurBackend.StructuredEntry
open Aiur

private def sourceSig (first : Src.CId) (binder : Src.Binder := {}) : Src.Term :=
  .pi binder (.const first []) (.pi {} (.const 1 []) (.const 1 []))


private def layout : ByteListLayout := ⟨0, 0, 1, "C0", "C1"⟩

private def root : Fir.Fun := {
  key := .const 3 []
  params := [(0, .tobj), (1, .tobj)]
  vars := 2
  body := .case 0 [
    .mk (.src 1) (.ret (.lit (.nat 0))),
    .mk (.src 2) (.ret (.var 1))] none }

private def listCaller (withHead : Bool) : Fir.Fun := {
  key := .const (if withHead then 5 else 4) []
  params := [(0, .tobj)]
  vars := 3
  body := .bind 1 (.ctor ⟨.src 1, 0, 0, 0, []⟩ [])
    (if withHead then
      .bind 2 (.ctor ⟨.src 2, 1, 2, 0, [.shared, .shared]⟩ [.lit (.nat 42), .var 1])
        (.tcall 0 [.var 2, .var 0])
     else .tcall 0 [.var 1, .var 0]) }

private def program : Program := {
  funs := Src.NatMap.ofDense [root, listCaller false, listCaller true]
  size := 3
  exports := [0]
  ctors := [⟨.src 1, 0, 0⟩, ⟨.src 2, 1, 2⟩]
  known := {} }

private def callerShapes : Fir.Shape.FunShapes := {
  params := [.natLt 256]
  ret := .natLt 256
  vars := Src.NatMap.ofDense [.natLt 256, .data 0, .data 0] }

private def shapes : Fir.Shape.ShapeCert := {
  funs := Src.NatMap.ofDense [
    { params := [.data 0, .natLt 256]
      ret := .natLt 256
      vars := Src.NatMap.ofDense [.data 0, .natLt 256] }, callerShapes, callerShapes]
  datas := [⟨0, [], [(.src 1, []), (.src 2, [.natLt 256, .data 0])], false, []⟩] }

private def input (bs : List UInt8) (n : Nat) : List Input := [.bytes layout bs, .scalar 256 n]

private def checked := checkInputs (functionsOnly program) shapes


private abbrev F := Library.U32.Goldilocks.F

private def nilValue : SourceValue F := .construct (TypedRep.dataQName 0) "C0" []
private def consValue (b addr : Nat) : SourceValue F :=
  .construct (TypedRep.dataQName 0) "C1" [.field (b : F), .ptr (.enum (TypedRep.dataQName 0)) addr]


private def runFir (bs : List UInt8) (n : Nat) : Option Nat :=
  match Fir.run program 3 0 ((input bs n).map (Input.encode program)) with
  | .ok (.lit (.nat r)) => some r
  | _ => none


private def compiled : Except String (Bool × List Nat × List (String × Nat)) := do
  let (_, lp) ← lowerRoot program shapes 0 { autoInline := false }
  let entries := [Lower.qualified (Lower.funName 1), Lower.qualified (Lower.funName 2)]
  let prepared ← Modules.prepare (TypedLower.linkedProgram Library.U32.Goldilocks.F lp) entries
  let values ← entries.mapM fun e => do
    let (r, _) ← prepared.run e [.field 7]
    match r with
    | .field n => return n.val
    | _ => throw "expected a field scalar"
  let artifact ← prepared.compileOptimized
  let chips := artifact.circuit.artifact.system.chips.map fun chip => (chip.name, chip.numVars)
  pure (TypedWorld.checkTypedWorld prepared.environment.source lp, values, chips)

def suite : LSpec.Spec := LSpec.describe "Examples.StructuredEntry" do
  LSpec.itCheck "guard_001" (fun () =>
    matchesSignature 1 [2, 1] (sourceSig 2)
  )
  LSpec.itCheck "guard_002" (fun () =>
    !matchesSignature 1 [2, 1] (sourceSig 3)
  )
  LSpec.itCheck "guard_003" (fun () =>
    !matchesSignature 1 [2, 1] (sourceSig 2 { rel := .prf })
  )
  LSpec.itCheck "guard_004" (fun () =>
    !matchesSignature 2 [2, 1] (sourceSig 2)
  )
  LSpec.itCheck "guard_005" (fun () =>
    checked 0 (input [] 0)
  )
  LSpec.itCheck "guard_006" (fun () =>
    checked 0 (input [0, 255] 255)
  )
  LSpec.itCheck "guard_007" (fun () =>
    !checked 0 (input [] 256)
  )
  LSpec.itCheck "guard_008" (fun () =>
    !checked 1 (input [] 0)
  )
  LSpec.itCheck "guard_009" (fun () =>
    !checked 0 [.scalar 256 0, .bytes layout []]
  )
  LSpec.itCheck "guard_010" (fun () =>
    !checked 0 [.bytes { layout with consCtor := "C0" } [], .scalar 256 0]
  )
  LSpec.itCheck "guard_011" (fun () =>
    matchesValues ZMod.val [nilValue] (input [42] 7) [consValue 42 0, .field 7]
  )
  LSpec.itCheck "guard_012" (fun () =>
    !matchesValues ZMod.val [nilValue] (input [41] 7) [consValue 42 0, .field 7]
  )
  LSpec.itCheck "guard_013" (fun () =>
    !matchesValues ZMod.val [nilValue] (input [42] 7) [consValue 42 1, .field 7]
  )
  LSpec.itCheck "guard_014" (fun () =>
    !matchesValues ZMod.val [nilValue] (input [0] 7) [consValue 256 0, .field 7]
  )
  LSpec.itCheck "guard_015" (fun () =>
    runFir [] 7 == some 0
  )
  LSpec.itCheck "guard_016" (fun () =>
    runFir [42] 7 == some 7
  )
  LSpec.itCheck "guard_017" (fun () =>
    TypedBackward.coreProgram (functionsOnly program) shapes
  )
  LSpec.itCheck "guard_018" (fun () =>
    (lowerRoot program shapes 1).toOption.isNone
  )
  LSpec.itCheck "guard_019" (fun () =>
         match compiled with
    | .ok (true, [0, 7], chips) =>
      [0, 1, 2].all fun id => chips.any fun (name, width) =>
        name == Lower.qualified (Lower.funName id) && decide (0 < width)
    | _ => false
  )

end StructuredEntrySection

namespace RecursiveGoldilocksSection
open StarkWire
open IxCCAiur.Examples.RecursiveGoldilocks

def suite : LSpec.Spec := LSpec.describe "Examples.RecursiveGoldilocks" do
  LSpec.itCheck "guard_001" (fun () =>
    checkCase false (glPrime - 1) (glPrime - 1) 1 == 1
  )
  LSpec.itCheck "guard_002" (fun () =>
    checkCase false (glPrime - 1) (glPrime - 1) 2 == 0
  )
  LSpec.itCheck "guard_003" (fun () =>
    checkCase false glPrime 1 0 == 0
  )
  LSpec.itCheck "guard_004" (fun () =>
    checkCase false 0 1 0 == 1
  )
  LSpec.itCheck "guard_005" (fun () =>
    checkCase false 0 0 0 true == 1
  )
  LSpec.itCheck "guard_006" (fun () =>
    checkCase false (glPrime - 1) (glPrime - 1) 1 true == 1
  )
  LSpec.itCheck "guard_007" (fun () =>
    checkCase true (glPrime - 1) 1 0 == 1
  )
  LSpec.itCheck "guard_008" (fun () =>
    checkCase true (glPrime - 1) (glPrime - 1) (glPrime - 2) == 1
  )
  LSpec.itCheck "guard_009" (fun () =>
    checkCase true 0 0 0 == 1
  )
  LSpec.itCheck "guard_010" (fun () =>
    checkCase true 0 0 0 true == 1
  )
  LSpec.itCheck "guard_011" (fun () =>
    checkCase true (glPrime - 1) (glPrime - 1) (glPrime - 2) true == 1
  )
  LSpec.itCheck "guard_012" (fun () =>
    checkCase true (glPrime - 1) 1 1 == 0
  )
  LSpec.itCheck "guard_013" (fun () =>
    checkCase true glPrime 1 1 == 0
  )
  LSpec.itCheck "guard_014" (fun () =>
    isCanonicalWireWord (u64BytesOnto (u64BytesOfNat (glPrime - 1)) .nil)
  )
  LSpec.itCheck "guard_015" (fun () =>
    !isCanonicalWireWord (u64BytesOnto (u64BytesOfNat glPrime) .nil)
  )

end RecursiveGoldilocksSection

namespace MmcsPureSection
open MmcsPure

/-! ## Pure Lean Self-Checks (`#guard`) -/

-- 1. Official BLAKE3("") test vector:
--    af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262
private def zeroBlock16 : Block16 :=
  { m0 := 0, m1 := 0, m2 := 0, m3 := 0, m4 := 0, m5 := 0, m6 := 0, m7 := 0
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

private def officialEmptyBlake3 : Digest32 :=
  { w0 := 0xb94913af, w1 := 0xa6a1f9f5, w2 := 0xea4d40a0, w3 := 0x49c9dc36
    w4 := 0xc925cb9b, w5 := 0xb712c1ad, w6 := 0xca939acc, w7 := 0x62321fe4 }


-- 2. Verify `v6MerkleCompressCv` matches `BLAKE3 derive_key_context("multi-stark/v6/merkle/compress")`:
--    30 bytes, flags = CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT = 1 + 2 + 8 + 32 = 43.
private def v6ContextBlock : Block16 :=
  { m0 := 0x746c756d, m1 := 0x74732d69, m2 := 0x2f6b7261, m3 := 0x6d2f3676
    m4 := 0x6c6b7265, m5 := 0x6f632f65, m6 := 0x6572706d, m7 := 0x00007373
    m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }


-- 3. `entryStructural`: valid opening returns 1; any tampering returns 0.

-- 4. `entryBlake3`: committed root matches direct compression, valid opening returns 1,
--    and any tampering returns 0.

def suite : LSpec.Spec := LSpec.describe "Examples.MmcsPure" do
  LSpec.itCheck "guard_001: af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" (fun () =>
    blake3CompressInit blake3IV zeroBlock16 0 11 == officialEmptyBlake3
  )
  LSpec.itCheck "guard_002: 30 bytes, flags = CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT = " (fun () =>
    blake3CompressInit blake3IV v6ContextBlock 30 43 == v6MerkleCompressCv
  )
  LSpec.itCheck "guard_003: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 20 30 40 2 == 1
  )
  LSpec.itCheck "guard_004: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 21 30 40 2 == 0
  )
  LSpec.itCheck "guard_005: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 20 31 40 2 == 0
  )
  LSpec.itCheck "guard_006: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 20 30 41 2 == 0
  )
  LSpec.itCheck "guard_007: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 20 30 40 3 == 0
  )
  LSpec.itCheck "guard_008: 3. `entryStructural`: valid opening returns 1; any tampering returns 0." (fun () =>
    entryStructural 20 30 40 1 == 0
  )
  LSpec.itCheck "guard_009: and any tampering returns 0." (fun () =>
         expectedBlake3Root ==
    mmcsCompress32 (mmcsCompress32 (mkDigest32 13) (mkDigest32 7)) (mkDigest32 113)
  )
  LSpec.itCheck "guard_010: and any tampering returns 0." (fun () =>
    entryBlake3 7 13 1 == 1
  )
  LSpec.itCheck "guard_011: and any tampering returns 0." (fun () =>
    entryBlake3 8 13 1 == 0
  )
  LSpec.itCheck "guard_012: and any tampering returns 0." (fun () =>
    entryBlake3 7 14 1 == 0
  )
  LSpec.itCheck "guard_013: and any tampering returns 0." (fun () =>
    entryBlake3 7 13 0 == 0
  )
  LSpec.itCheck "guard_014: and any tampering returns 0." (fun () =>
    entryBlake3 7 13 2 == 0
  )
  LSpec.itCheck "guard_015: and any tampering returns 0." (fun () =>
    entryBlake3 7 13 3 == 0
  )

end MmcsPureSection

def suite : LSpec.Spec := LSpec.describe "Examples" do
  CurveOpsPureSection.suite
  MultiStarkV6PureSection.suite
  FriPureSection.suite
  KzgAlgebraPureSection.suite
  StructuredEntrySection.suite
  RecursiveGoldilocksSection.suite
  MmcsPureSection.suite

end IxCCAiurTests.ExamplesTests

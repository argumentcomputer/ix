import LSpec
import IxCCAiur.Compression.Groth16X86

/-! # Compiled LSpec Suite for `IxCCAiur.Compression.Groth16X86`

Migrated verbatim from inline `#guard` assertions in `Groth16X86.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.Groth16X86Tests

open Groth16X86

/-! ## Section 8: Cryptographic Ground-Truth `#guard` Verification Suite -/


private def limb9ToNat (a : Limb9) : Nat :=
  a.l0 + (2 ^ 29) * (a.l1 + (2 ^ 29) * (a.l2 + (2 ^ 29) * (a.l3 +
    (2 ^ 29) * (a.l4 + (2 ^ 29) * (a.l5 + (2 ^ 29) * (a.l6 +
      (2 ^ 29) * (a.l7 + (2 ^ 29) * a.l8)))))))

private def fqToNat (a : Limb9) : Nat := limb9ToNat (fqFromMont a)
private def frToNat (a : Limb9) : Nat := limb9ToNat (frFromMont a)

private def bn254P : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

private def bn254R : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

-- 1. BN254 Fq & Fr Montgomery field laws

-- 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws
private def sampleFp12 : Fp12 :=
  { c0 := { c0 := { c0 := fqOfNat 2, c1 := fqOfNat 3 }
            c1 := { c0 := fqOfNat 5, c1 := fqOfNat 7 }
            c2 := { c0 := fqOfNat 11, c1 := fqOfNat 13 } }
    c1 := { c0 := { c0 := fqOfNat 17, c1 := fqOfNat 19 }
            c1 := { c0 := fqOfNat 23, c1 := fqOfNat 29 }
            c2 := { c0 := fqOfNat 31, c1 := fqOfNat 37 } } }

private def sampleFp12B : Fp12 :=
  { c0 := { c0 := { c0 := fqOfNat 41, c1 := fqOfNat 43 }
            c1 := { c0 := fqOfNat 47, c1 := fqOfNat 53 }
            c2 := { c0 := fqOfNat 59, c1 := fqOfNat 61 } }
    c1 := { c0 := { c0 := fqOfNat 67, c1 := fqOfNat 71 }
            c1 := { c0 := fqOfNat 73, c1 := fqOfNat 79 }
            c2 := { c0 := fqOfNat 83, c1 := fqOfNat 89 } } }


-- 3. Curve G1, G2 on-curve & prime-order subgroup checks

-- 4. Exact bit-for-bit match with `ark-bn254 0.5.0` `Bn254::multi_miller_loop([G1], [G2])`
private def fp12Coords (f : Fp12) : List Nat :=
  [ fqToNat f.c0.c0.c0, fqToNat f.c0.c0.c1,
    fqToNat f.c0.c1.c0, fqToNat f.c0.c1.c1,
    fqToNat f.c0.c2.c0, fqToNat f.c0.c2.c1,
    fqToNat f.c1.c0.c0, fqToNat f.c1.c0.c1,
    fqToNat f.c1.c1.c0, fqToNat f.c1.c1.c1,
    fqToNat f.c1.c2.c0, fqToNat f.c1.c2.c1 ]

private def arkBn254MlGenCoords : List Nat :=
  [ 7839923261617885508987657002451344696432320114614434307852847339179413313131,
    12717477091189878191750757105631642814394974815225599372235521871186456047185,
    4495351289242968368489443409990120909266958997534941096233383580904652570968,
    18260482371840806269258274155140294304605237478103224910052874688449597450291,
    1279265302254125767302656014297491966433341127593655239766626748952970630698,
    1388121835306334572356808027484473543889687237652069077660202994440235528548,
    19852083908929483692825705709699891513888357475021762293723964644225448489959,
    19585424606244653125874350451545466165975231973942042158315113677433890127948,
    16200718250890395597511978989568765255542844217061356566590841434924851848883,
    18471953788557918301135801699439586176981449163871144189161405096649508064561,
    17475922307275585000629274569182183704942867998604624902575839562555121108505,
    4598062826746979912844329033999650324061844598778337136104700815112494089718 ]


-- 5. Full exact BN254 optimal Ate pairing bilinearity: e([7]G1, [11]G2) == e([77]G1, G2) ≠ 1

-- 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, infinity VK anchors)
private def bn254PBytesBE : List Nat := [
  0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
  0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47
]

private def bn254Pm1BytesBE : List Nat := [
  0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
  0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x46
]


-- 7. Dynamic 928-byte packet & separate-slice verification on the real 6.62M-R1CS PLONK-wrapper proof
private def plonkWrapperPacket928 : List Nat :=
  plonkWrapperVkBytes ++ plonkWrapperProofBytes ++ plonkWrapperClaimBytes


-- 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7)

-- 9. Numeric state-machine wrapper protocol check (mode 0 -> '1\n', exit 0; mode 4 -> '1\n', exit 0)

def suite : LSpec.Spec := LSpec.describe "Groth16X86" do
  LSpec.itCheck "guard_001: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    limb9ToNat fqP == bn254P
  )
  LSpec.itCheck "guard_002: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    limb9ToNat frR == bn254R
  )
  LSpec.itCheck "guard_003: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat fqOne == 1
  )
  LSpec.itCheck "guard_004: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat fqTwo == 2
  )
  LSpec.itCheck "guard_005: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat fqThree == 3
  )
  LSpec.itCheck "guard_006: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat (fqMul fqTwo fqTwoInv) == 1
  )
  LSpec.itCheck "guard_007: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat (fqMul (fqOfNat 123456789) (fqInv (fqOfNat 123456789))) == 1
  )
  LSpec.itCheck "guard_008: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    frToNat (frMul (frOfNat 987654321) (frInv (frOfNat 987654321))) == 1
  )
  LSpec.itCheck "guard_009: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    frToNat (frSub (frOfNat 10) (frOfNat 25)) == bn254R - 15
  )
  LSpec.itCheck "guard_010: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    fqToNat (fqSub (fqOfNat 7) (fqOfNat 19)) == bn254P - 12
  )
  LSpec.itCheck "guard_011: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    frToNat (frPow (frOfNat 5) (limb9OfNat 3)) == 125
  )
  LSpec.itCheck "guard_012: 1. BN254 Fq & Fr Montgomery field laws" (fun () =>
    frToNat (frPow (frOfNat 7) (limb9OfNat 0)) == 1
  )
  LSpec.itCheck "guard_013: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12IsOne (fp12Mul sampleFp12 (fp12Inv sampleFp12)) == true
  )
  LSpec.itCheck "guard_014: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12Eq (fp12Sqr sampleFp12) (fp12Mul sampleFp12 sampleFp12) == true
  )
  LSpec.itCheck "guard_015: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12Eq (fp12Frob3 sampleFp12) (fp12Frob1 (fp12Frob2 sampleFp12)) == true
  )
  LSpec.itCheck "guard_016: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12Eq (fp12Frob3 (fp12Frob3 sampleFp12)) (fp12Conj sampleFp12) == true
  )
  LSpec.itCheck "guard_017: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12Eq (fp12Frob1 (fp12Mul sampleFp12 sampleFp12B))
                  (fp12Mul (fp12Frob1 sampleFp12) (fp12Frob1 sampleFp12B)) == true
  )
  LSpec.itCheck "guard_018: 2. Fp2, Fp6, Fp12 tower arithmetic & Frobenius laws" (fun () =>
    fp12Eq (fp12Frob2 (fp12Mul sampleFp12 sampleFp12B))
                  (fp12Mul (fp12Frob2 sampleFp12) (fp12Frob2 sampleFp12B)) == true
  )
  LSpec.itCheck "guard_019: 3. Curve G1, G2 on-curve & prime-order subgroup checks" (fun () =>
    g1OnCurve g1Gen == true
  )
  LSpec.itCheck "guard_020: 3. Curve G1, G2 on-curve & prime-order subgroup checks" (fun () =>
    g2OnCurve g2Gen == true
  )
  LSpec.itCheck "guard_021: 3. Curve G1, G2 on-curve & prime-order subgroup checks" (fun () =>
    g2InSubgroup g2Gen == true
  )
  LSpec.itCheck "guard_022: 3. Curve G1, G2 on-curve & prime-order subgroup checks" (fun () =>
    g1OnCurve { x := fqOne, y := fqThree, isInf := 0 } == false
  )
  LSpec.itCheck "guard_023: 3. Curve G1, G2 on-curve & prime-order subgroup checks" (fun () =>
    g2OnCurve { x := bn254G2GenX, y := fp2Add bn254G2GenY fp2One, isInf := 0 } == false
  )
  LSpec.itCheck "guard_024: 4. Exact bit-for-bit match with `ark-bn254 0.5.0` `Bn254::multi_miller_l" (fun () =>
    fp12Coords (bn254MillerLoop1 g1Gen g2Gen) == arkBn254MlGenCoords
  )
  LSpec.itCheck "guard_025: 5. Full exact BN254 optimal Ate pairing bilinearity: e([7]G1, [11]G2) ==" (fun () =>
      let e1 := bn254Pairing (g1Mul (frOfNat 7) g1Gen) (g2Mul (frOfNat 11) g2Gen)
      let e2 := bn254Pairing (g1Mul (frOfNat 77) g1Gen) g2Gen
      (!fp12IsOne e1) && fp12Eq e1 e2
  )
  LSpec.itCheck "guard_026: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    (decodeFqRawBEStream bn254PBytesBE).isNone == true
  )
  LSpec.itCheck "guard_027: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
      match decodeFqRawBEStream bn254Pm1BytesBE with
      | some (raw, []) => limb9ToNat raw == bn254P - 1
      | _ => false
  )
  LSpec.itCheck "guard_028: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    (decodeFqRawBEStream (256 :: bn254Pm1BytesBE.tail)).isNone == true
  )
  LSpec.itCheck "guard_029: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    plonkWrapperVkBytes.length == 640
  )
  LSpec.itCheck "guard_030: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    plonkWrapperProofBytes.length == 256
  )
  LSpec.itCheck "guard_031: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    plonkWrapperClaimBytes.length == 32
  )
  LSpec.itCheck "guard_032: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    (decodeVk2Evm (List.replicate 64 0 ++ plonkWrapperVkBytes.drop 64)).isNone == true
  )
  LSpec.itCheck "guard_033: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    (decodeProof256 (plonkWrapperProofBytes ++ [0])).isNone == true
  )
  LSpec.itCheck "guard_034: 6. Strict binary decoder boundary checks (Fq == p, non-byte, length, inf" (fun () =>
    (decodeClaimDigest32 (plonkWrapperClaimBytes.drop 1)).isNone == true
  )
  LSpec.itCheck "guard_035: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    plonkWrapperPacket928.length == 928
  )
  LSpec.itCheck "guard_036: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    verifyGroth16Packet plonkWrapperPacket928 == true
  )
  LSpec.itCheck "guard_037: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    verifyGroth16Packet (plonkWrapperPacket928.drop 1) == false
  )
  LSpec.itCheck "guard_038: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    verifyGroth16Packet (plonkWrapperPacket928 ++ [0]) == false
  )
  LSpec.itCheck "guard_039: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    verifyGroth16Packet (xorByteAt plonkWrapperPacket928 927 1) == false
  )
  LSpec.itCheck "guard_040: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    decodeHexAscii [48, 120] == none
  )
  LSpec.itCheck "guard_041: 7. Dynamic 928-byte packet & separate-slice verification on the real 6.6" (fun () =>
    decodeHexAscii [57, 97, 70, 48] == some [0x9a, 0xf0]
  )
  LSpec.itCheck "guard_042: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 0 == 1
  )
  LSpec.itCheck "guard_043: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 1 == 0
  )
  LSpec.itCheck "guard_044: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 2 == 0
  )
  LSpec.itCheck "guard_045: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 3 == 0
  )
  LSpec.itCheck "guard_046: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 4 == 1
  )
  LSpec.itCheck "guard_047: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 5 == 0
  )
  LSpec.itCheck "guard_048: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 6 == 0
  )
  LSpec.itCheck "guard_049: 8. Standalone x86-64 entrypoint positive & negative controls (modes 0..7" (fun () =>
    groth16X86Main 7 == 0
  )
  LSpec.itCheck "guard_050: 9. Numeric state-machine wrapper protocol check (mode 0 -> '1'n', exit 0" (fun () =>
      let r0 := groth16MachineStep 0 1
      let s1 := r0 / 2048
      let r1 := groth16MachineStep s1 48 -- ASCII '0'
      let s2 := r1 / 2048
      let r2 := groth16MachineStep s2 256 -- endOfArgument -> runs mode 0 (real 256B PLONK-wrapper verify)
      let ch := (r2 % 2048) / 8
      let s3 := r2 / 2048
      let r3 := groth16MachineStep s3 0 -- written -> newline
      let nl := (r3 % 2048) / 8
      let s4 := r3 / 2048
      let r4 := groth16MachineStep s4 0 -- written -> exit 0
      ch == 49 && nl == 10 && (r4 % 2048) == 3
  )
  LSpec.itCheck "guard_051: 9. Numeric state-machine wrapper protocol check (mode 0 -> '1'n', exit 0" (fun () =>
      let r0 := groth16MachineStep 0 1
      let s1 := r0 / 2048
      let r1 := groth16MachineStep s1 52 -- ASCII '4'
      let s2 := r1 / 2048
      let r2 := groth16MachineStep s2 256 -- endOfArgument -> runs mode 4
      let ch := (r2 % 2048) / 8
      let s3 := r2 / 2048
      let r3 := groth16MachineStep s3 0 -- written -> newline
      let nl := (r3 % 2048) / 8
      let s4 := r3 / 2048
      let r4 := groth16MachineStep s4 0 -- written -> exit 0
      ch == 49 && nl == 10 && (r4 % 2048) == 3
  )

end IxCCAiurTests.Groth16X86Tests

import LSpec
import IxCCAiur.Compression.PlonkVerifierTest
import IxCCAiur.Compression.PlonkVerifierNativeTest

/-! # Compiled LSpec Suite for `PlonkVerifierTest` and `PlonkVerifierNativeTest`

Migrated verbatim from inline `#guard` assertions across the PLONK verifier fixtures. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.PlonkVerifierTests

namespace SoliditySection
open IxCCAiur.Compression.PlonkTranscript
open IxCCAiur.Compression.PlonkVerifier
open IxCCAiur.Compression.PlonkVerifierTest

def suite : LSpec.Spec := LSpec.describe "PlonkVerifierTest" do
  LSpec.itCheck "guard_001: Every constant is a curve point (`pt` falls back to infinity otherwise)." (fun () =>
         [releaseVk.ql, releaseVk.qr, releaseVk.qm, releaseVk.qo, releaseVk.qk, releaseVk.s1,
    releaseVk.s2, releaseVk.s3, releaseVk.g1].all fun P => P.1.isSome
  )
  LSpec.itCheck "guard_002: Every constant is a curve point (`pt` falls back to infinity otherwise)." (fun () =>
    releaseVk.qcp.all fun P => P.1.isSome
  )
  LSpec.itCheck "guard_003: Every constant is a curve point (`pt` falls back to infinity otherwise)." (fun () => decide (
    H (vkBytes releaseVk) = releaseVkNativeSha256
  ))
  LSpec.itCheck "guard_004: Every constant is a curve point (`pt` falls back to infinity otherwise)." (fun () => decide (
    H (vkBytes releaseVk) ≠ releaseVkSha256
  ))
  LSpec.itCheck "guard_005: Every constant is a curve point (`pt` falls back to infinity otherwise)." (fun () =>
    vkValid releaseVk
  )
  LSpec.itCheck "guard_006: Decoding" (fun () => decide (
    proofBytes.length = solidityProofSize 1
  ))
  LSpec.itCheck "guard_007: Decoding" (fun () =>
    (decodeSolidityProof proofBytes 1).isSome
  )
  LSpec.itCheck "guard_008: Decoding" (fun () =>
    (decodeSolidityProof proofBytes.dropLast 1).isNone
  )
  LSpec.itCheck "guard_009: Decoding" (fun () =>
    (decodeSolidityProof (proofBytes ++ [0]) 1).isNone
  )
  LSpec.itCheck "guard_010: `IxPlonkVerifier.t.sol` `testMalformedProofs`: `wrong[0] ^= 1` moves `L`" (fun () =>
    (decodeSolidityProof (flipByte proofBytes 0 1) 1).isNone
  )
  LSpec.itCheck "guard_011: The fixture proof verifies for its claim digest (`IxPlonkVerifier.t.sol`" (fun () =>
    verifyStatement releaseVk releaseVkNativeSha256 proofBytes claimDigest
  )
  LSpec.itCheck "guard_012: Both digest halves are bound (`testBothDigestHalvesAreBound`: `digest ^ " (fun () =>
    !verifyStatement releaseVk releaseVkNativeSha256 proofBytes (flipByte claimDigest 31 1)
  )
  LSpec.itCheck "guard_013: Both digest halves are bound (`testBothDigestHalvesAreBound`: `digest ^ " (fun () =>
    !verifyStatement releaseVk releaseVkNativeSha256 proofBytes (flipByte claimDigest 15 1)
  )
  LSpec.itCheck "guard_014: A perturbed proof byte that still decodes: the low bit of `S2(ζ)` (bytes" (fun () =>
    (decodeSolidityProof (flipByte proofBytes 543 1) 1).isSome
  )
  LSpec.itCheck "guard_015: A perturbed proof byte that still decodes: the low bit of `S2(ζ)` (bytes" (fun () =>
    !verifyStatement releaseVk releaseVkNativeSha256 (flipByte proofBytes 543 1) claimDigest
  )
  LSpec.itCheck "guard_016: A different pinned key digest (the gnark-layout digest, and zero)." (fun () =>
    !verifyStatement releaseVk releaseVkSha256 proofBytes claimDigest
  )
  LSpec.itCheck "guard_017: A different pinned key digest (the gnark-layout digest, and zero)." (fun () =>
    !verifyStatement releaseVk (hexVec32 "00") proofBytes claimDigest
  )
  LSpec.itCheck "guard_018: A key differing in one field (the public-input count) changes the digest" (fun () =>
         !verifyStatement { releaseVk with numPublicInputs := 3 } releaseVkNativeSha256 proofBytes
    claimDigest
  )
  LSpec.itCheck "guard_019: A key with `Ql` replaced, under its own digest: the transcript and the p" (fun () =>
         let vk := { releaseVk with ql := releaseVk.qr }
    !verifyStatement vk (H (vkBytes vk)) proofBytes claimDigest
  )
  LSpec.itCheck "guard_020: A key with `Ql` replaced, under its own digest: the transcript and the p" (fun () =>
    nativeCheck 0
  )
  LSpec.itCheck "guard_021: A key with `Ql` replaced, under its own digest: the transcript and the p" (fun () =>
    !nativeCheck 1
  )

end SoliditySection

namespace NativeSection
open IxCCAiur.Compression.PlonkTranscript
open IxCCAiur.Compression.PlonkVerifier
open IxCCAiur.Compression.PlonkVerifierTest
open IxCCAiur.Compression.PlonkVerifierNativeTest

def suite : LSpec.Spec := LSpec.describe "PlonkVerifierNativeTest" do
  LSpec.itCheck "guard_001: The native-bytes verifier on the `nat-add-comm` BN254 fixture" (fun () => decide (
    nativeBytes.length = 13 + 32 * 10 + 32 * 8
  ))
  LSpec.itCheck "guard_002: The native-bytes verifier on the `nat-add-comm` BN254 fixture" (fun () =>
    (decodeNativeProof nativeBytes).isSome
  )
  LSpec.itCheck "guard_003: The native-bytes verifier on the `nat-add-comm` BN254 fixture" (fun () => decide (
    (decodeNativeProof nativeBytes).map encodeNativeProof = some nativeBytes
  ))
  LSpec.itCheck "guard_004: The native-bytes verifier on the `nat-add-comm` BN254 fixture" (fun () =>
    verifyNative releaseVk releaseVkNativeSha256 nativeBytes pub
  )
  LSpec.itCheck "guard_005: The native-bytes verifier on the `nat-add-comm` BN254 fixture" (fun () =>
    verifyNativeStatement releaseVk releaseVkNativeSha256 nativeBytes claimDigest
  )
  LSpec.itCheck "guard_006: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    !verifyNativeStatement releaseVk releaseVkNativeSha256 nativeBytes (flipByte claimDigest 31 1)
  )
  LSpec.itCheck "guard_007: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    (decodeNativeProof nativeBytes.dropLast).isNone
  )
  LSpec.itCheck "guard_008: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    (decodeNativeProof (nativeBytes ++ [0])).isNone
  )
  LSpec.itCheck "guard_009: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    (decodeNativeProof (flipByte nativeBytes 0 1)).isNone
  )
  LSpec.itCheck "guard_010: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    (decodeNativeProof (flipByte nativeBytes 8 3)).isNone
  )
  LSpec.itCheck "guard_011: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    !verifyNative releaseVk releaseVkNativeSha256 (flipByte nativeBytes (13 + 31) 0x80) pub
  )
  LSpec.itCheck "guard_012: `y`-sign bit (a different point, or no point), and a non-canonical scala" (fun () =>
    (decodeNativeProof (flipByte nativeBytes (13 + 32 * 10 + 31) 0xf0)).isNone
  )

end NativeSection

def suite : LSpec.Spec := LSpec.describe "PlonkVerifier" do
  SoliditySection.suite
  NativeSection.suite

end IxCCAiurTests.PlonkVerifierTests

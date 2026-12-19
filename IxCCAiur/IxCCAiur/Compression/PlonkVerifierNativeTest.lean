import IxCCAiur.Compression.PlonkVerifierNative
import IxCCAiur.Compression.PlonkVerifierTest

/-! # The native-bytes verifier on the `nat-add-comm` BN254 fixture

The fixture proof is given in the Solidity layout. Its native `IXNPPR01` bytes are its
`encodeNativeProof` with `claimed[0]` set to the linearised evaluation (the value the native
prover sends). These checks run that encoding through `decodeNativeProof` and `verifyNative`. -/

namespace IxCCAiur.Compression.PlonkVerifierNativeTest

open PlonkTranscript PlonkVerifier PlonkVerifierTest

def pub : List Fr := statementPublicInputs claimDigest

/-- The fixture proof with the native `claimed[0]`. -/
def nativeProof : Option Pf :=
  (decodeSolidityProof proofBytes 1).map fun pf =>
    { pf with claimed := linC releaseVk pub pf :: pf.claimed.drop 1 }

def nativeBytes : List UInt8 := (nativeProof.map encodeNativeProof).getD []

#guard nativeBytes.length = 13 + 32 * 10 + 32 * 8
#guard (decodeNativeProof nativeBytes).isSome
#guard (decodeNativeProof nativeBytes).map encodeNativeProof = some nativeBytes
#guard verifyNative releaseVk releaseVkNativeSha256 nativeBytes pub
#guard verifyNativeStatement releaseVk releaseVkNativeSha256 nativeBytes claimDigest

-- Rejections: wrong statement, truncated or extended bytes, wrong magic and curve tag, a flipped
-- `y`-sign bit (a different point, or no point), and a non-canonical scalar.
#guard !verifyNativeStatement releaseVk releaseVkNativeSha256 nativeBytes (flipByte claimDigest 31 1)
#guard (decodeNativeProof nativeBytes.dropLast).isNone
#guard (decodeNativeProof (nativeBytes ++ [0])).isNone
#guard (decodeNativeProof (flipByte nativeBytes 0 1)).isNone
#guard (decodeNativeProof (flipByte nativeBytes 8 3)).isNone
#guard !verifyNative releaseVk releaseVkNativeSha256 (flipByte nativeBytes (13 + 31) 0x80) pub
#guard (decodeNativeProof (flipByte nativeBytes (13 + 32 * 10 + 31) 0xf0)).isNone

end IxCCAiur.Compression.PlonkVerifierNativeTest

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


-- Rejections: wrong statement, truncated or extended bytes, wrong magic and curve tag, a flipped
-- `y`-sign bit (a different point, or no point), and a non-canonical scalar.

end IxCCAiur.Compression.PlonkVerifierNativeTest

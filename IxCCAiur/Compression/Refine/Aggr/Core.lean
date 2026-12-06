import IxCCAiur.Compression.RecursionEntryPure

/-! # The decode/verify core from its steps (`Refine.Aggr.Core`)

`RecursionEntryPure.verifyBatchBytesCore 1` accepts the key, claims and proof bytes exactly when
each of its steps does: the key and claims decode, the proof decodes at the key's pinning flag,
the batch verifies under the security floor, and its claims are the decoded claims.
`verifyBatchBytesCore_of_steps` is the direction the refinement uses: the deployed child check
establishes each step, and the proof bytes are a canonical encoding that reads back to the
verified batch. -/

set_option autoImplicit false

namespace Refine.Aggr

open StarkWire CompressWrapPure RecursionEntryPure

theorem verifyBatchBytesCore_of_steps {kb cb pb : ByteList} {B : BatchProof}
    (hs : (readSystem kb).ok = 1) (hc : (readClaims cb).ok = 1)
    (hrt : readBatchProof (readSystem kb).val.params.pinning pb = ⟨1, B, .nil⟩)
    (hv : (verifyBatchWithFloor 1 (readSystem kb).val B).ok = 1)
    (ha : assertSameClaims (verifyBatchWithFloor 1 (readSystem kb).val B).claims
      (readClaims cb).val = 1) :
    verifyBatchBytesCore 1 kb cb pb = 1 := by
  simp [verifyBatchBytesCore, hs, hc, hrt, hv, ha]

end Refine.Aggr

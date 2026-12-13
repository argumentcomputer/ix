import IxCCAiur.Compression.CompressWrapPure

set_option autoImplicit false
open scoped Ix.Circuit
open StarkWire

namespace VerifierEntries

/-- The first compression hop accepts the aggregate key and claims bound by the public statement.
The recursive entry ABI supplies the key, claims and proof through private byte streams. -/
@[circuit_noinline]
def verifyCompressWrap (reserved statement : Digest32Words) (vk claims proof : ByteList) : Nat :=
  CompressWrapPure.verifyRootBytesWithFloor 1
    reserved.w0 reserved.w1 reserved.w2 reserved.w3 reserved.w4 reserved.w5 reserved.w6 reserved.w7
    statement.w0 statement.w1 statement.w2 statement.w3
    statement.w4 statement.w5 statement.w6 statement.w7 vk claims proof

end VerifierEntries

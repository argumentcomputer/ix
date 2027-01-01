module
public import Ix.Aiur.Protocol

set_option autoImplicit false

/-! # Packed claim-digest key (`Ix.IxVM.PackedDigest`)

Minimal leaf module defining `packedDigestKey` (16 packed little-endian `u32`
Goldilocks elements over all 64 bytes of an `Address`, definitionally equal to
`Aiur.packDigestWords`) and the frozen legacy 8-word `packedDigestKey8`, split
out of `Ix.IxVM.ClaimHarness` so runtime CLI and claims-bytes modules do not
import `Ix.CompileCertified`. -/

@[expose] public section

namespace Ix.IxVM.PackedDigest

/-- An `Address` as 16 packed-4-LE-byte field elements over all 64 bytes of `a.hash`:
    the `verify_claim` public-input (and ch-0 key) form, matching `B2M16::pack_digest`,
    `Aiur.packDigestWords`, and `IxVM.Refinement.packDigest`. -/
@[inline] def packedDigestKey (a : Address) : Array Aiur.G :=
  Aiur.packDigestWords a

/-- Legacy 8-word (`v6`, bytes `0..31`) packed-4-LE-byte digest key, retained frozen
    for retired `v6` outer-compression circuits (`IxVM.Refinement.packDigest8`). -/
@[inline] def packedDigestKey8 (a : Address) : Array Aiur.G :=
  let h := a.hash.data
  (Array.range 8).map fun i =>
    .ofNat (h[4*i]!.toNat + 256 * h[4*i+1]!.toNat
      + 65536 * h[4*i+2]!.toNat + 16777216 * h[4*i+3]!.toNat)

end Ix.IxVM.PackedDigest

end

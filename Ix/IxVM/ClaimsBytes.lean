module
public import Ix.Address
public import Ix.Aiur.Protocol
public import Ix.Claim
public import Ix.IxVM.PackedDigest
public import Ix.MultiStark.Wire

set_option autoImplicit false

/-! # Public claims bytes for `IxVM::verify_claim` (`Ix.IxVM.ClaimsBytes`)

Minimal leaf module defining the serialized batch-claims payload for a direct
`IxVM::verify_claim` proof (`ixvmClaimsBytes`), split out of `Ix.Cli.FormalAiur`
so proof modules (`Ix.Cert.IxVMBridge.ClaimsBytes`, `Ix.Cert.Aggr.*`, `IxCCAiur.*`)
never import CLI modules, `FormalAiurKeys`, or `Ix.IxVM.ClaimHarness`. -/

@[expose] public section

namespace Ix.Cli.FormalAiur

/-- The public claim of an IxVM proof of `claim`: the call of `IxVM::verify_claim` (entry
function `index`) on the packed digest of the claim's bytes, serialized as one batch claim. -/
def ixvmClaimsBytes (index : Nat) (claim : Ix.Claim) : ByteArray :=
  MultiStark.serializeClaims
    #[Aiur.buildClaim index
      (Ix.IxVM.PackedDigest.packedDigestKey (Address.blake3 (Ix.Claim.ser claim))) #[]]

end Ix.Cli.FormalAiur

namespace Ix.IxVM.ClaimsBytes

/-- Alias in `Ix.IxVM.ClaimsBytes` for `Ix.Cli.FormalAiur.ixvmClaimsBytes`. -/
abbrev ixvmClaimsBytes := Ix.Cli.FormalAiur.ixvmClaimsBytes

end Ix.IxVM.ClaimsBytes

end

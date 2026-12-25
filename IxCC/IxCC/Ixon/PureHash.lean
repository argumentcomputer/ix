import IxCC.Crypto.B2M16
import IxCC.Ixon.Address

/-!
# Pure `B2M16` addresses (zero external deps, `Blake3` retired)

`IxCC.Crypto.B2M16.AddressV1.b2m16Pure` is a total `Init`-only Lean
implementation of 64-byte RFC 7693 `BLAKE2b-512` `B2M16` (16 KiB streaming
Merkle tree; standard axioms only, zero `native_decide`, zero `@[extern]`, zero
`@[implemented_by]`). Every address IxCC computes is this hash, so no address on
the verifier path comes from foreign code or any external package.
-/

namespace IxCC.Ixon

/-- 64-byte `B2M16` content address of arbitrary bytes, computed in pure `Init`-only Lean. -/
def Address.b2m16Pure (x : ByteArray) : Address :=
  ⟨(IxCC.Crypto.B2M16.AddressV1.b2m16Pure x).hash,
    IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size x⟩

/-- Compatibility alias retained for downstream statements while referring
definitionally to `Address.b2m16Pure` (`64 B` `B2M16`). -/
abbrev Address.blake3Pure := Address.b2m16Pure

end IxCC.Ixon

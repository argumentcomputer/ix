import CryptixProofs.CertiFRI.P3.KeyCanonical
import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported

set_option autoImplicit false

/-! # Deployed key bytes are their key's encoding (`Ix.Cert.Aggr.KeyCanonical`)

CertiFRI proves the key decoder canonical: every byte string `Wire.decodeKey` accepts is the
encoding of the key it decodes to (`Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey`), so two byte
strings that decode to the same key are equal (`Cryptix.CertiFRI.P3.Wire.decodeKey_injective`). This file
applies it to the deployed key bytes: they are the encoding of the member of their key's family at
the root of their fixed traces, the form the tree's family dispatch tests node keys against.
-/

namespace Ix.Cert.Aggr.KeyCanonical

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **Deployed key bytes are a member of their key's family.** If `vk` decodes to `k` and passes
CertiFRI's imported-key checker, then `vk` is, byte for byte, the encoding of `keyWith k d₀` at the
root `d₀ = fixedRoot sys T` of the fixed traces, the form `familyIdx` tests node keys against. -/
theorem vk_eq_encodeKey_keyWith {P : Profile} {pre : Preset} {vk : ByteArray} {k : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool} (hdec : decodeKey vk = some k)
    (hchk : P.keyChecksPinnedImported pre vk T balance plain = true) :
    ∃ sys : System Goldilocks Digest, k.toPinnedSystem = some sys ∧
      vk = encodeKey (ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T)) := by
  obtain ⟨k', sys, hd, hs, -, -, -, hroot, -⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hchk
  obtain rfl : k' = k := Option.some.inj (hd.symm.trans hdec)
  refine ⟨sys, hs, ?_⟩
  rw [VerifyBytesPinnedImported.keyWith_eq_self hroot]
  exact (Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey hdec).symm

end Ix.Cert.Aggr.KeyCanonical

/-
  Thin re-export of `Cryptix.CertiXChaCha20` (unified `Cryptix` library), with
  the `Ix.TagRegistry.peekHeader` compatibility theorem for `EA 09`.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Cryptix.CertiXChaCha20

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Aead.XChaCha20Blake2b512

export Cryptix.CertiXChaCha20 (
  defaultVersion keySize nonce12Size hchachaNonceSize nonce24Size tagSize
  headerSize envelopeOverhead maxPlaintextSize envelopeHeader hasEnvelopeHeader
  word32 rotL32 quarterRound ChaChaState c0 c1 c2 c3 columnRound diagonalRound
  doubleRound doubleRounds rounds20 addState serializeState chacha20InitState
  chacha20Block hchacha20InitState hchacha20 xchacha20Subkey xchacha20Nonce12
  chacha20KeystreamAux chacha20Keystream xorWithKeystream chacha20Xor
  xchacha20Xor ctEq DerivedKeys deriveKeys buildTagInput computeTag
  SealedEnvelope encodeEnvelope decodeEnvelope? sealEnvelope open?
  ctEq_eq_true_iff ctEq_self xorWithKeystream_size xorWithKeystream_involution
  envelopeHeader_bytes chacha20Xor_involution xchacha20_xor_involution
  digest64_ofBytes_toBytes decodeEnvelope_encodeEnvelope seal_open_roundtrip
  open_wrong_tag_none
)

theorem header_roundtrip :
    Ix.TagRegistry.peekHeader envelopeHeader =
      .ok ⟨.sealedEnvelope, some Ix.IxVersion.current, 4, none⟩ := by
  rfl

end Ix.Crypto.Aead.XChaCha20Blake2b512

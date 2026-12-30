/-
  Thin re-export of `Cryptix.BlackQuartz.Envelope`, with the
  `header_matches_tag_registry` bridge lemma to `Ix.TagRegistry`.
-/

module

public import Ix.TagRegistry
public import Cryptix.BlackQuartz.Envelope
public import Ix.Crypto.BlackQuartz.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Envelope

open Ix
open Ix.TagRegistry

export Cryptix.BlackQuartz.Envelope (
  defaultVersion defaultMajor defaultMinor headerBytes envelopeBytes
  EnvelopeError algByte header header_bytes header_size encode decode decodeFor
  decode_encode decodeFor_encode decode_rejects_wrong_tag
  decode_rejects_wrong_version decode_rejects_truncated_header
  decode_rejects_truncated_payload decode_rejects_trailing_bytes
)

namespace EnvelopeError
export Cryptix.BlackQuartz.Envelope.EnvelopeError (
  truncatedHeader invalidTag invalidVersion unexpectedAlgorithm
  truncatedPayload trailingBytes
)
end EnvelopeError

/-- Exact `Ix.TagRegistry.ObjectTag` corresponding to `alg`. -/
def tagOf : Algorithm → ObjectTag
  | .blake2b256s => .slhDsaBlake2b256s
  | .shake256s   => .slhDsaShake256s

theorem header_matches_tag_registry (alg : Algorithm) :
    (header alg).data.toList = (tagOf alg).wireBytes ++ IxVersion.current.toBytes.data.toList := by
  rw [header_bytes]
  cases alg <;> decide

end Ix.Crypto.BlackQuartz.Envelope

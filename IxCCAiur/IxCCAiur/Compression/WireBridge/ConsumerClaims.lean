import IxCCAiur.Compression.WireBridge.StrictEntry
import IxCCAiur.Compression.AggregatePure
import Ix.Cert.MultiStark.KeyBoundsCore

/-! # The claims condition from the consumer's claim check (`WireBridge.ConsumerClaims`)

`claimsAtMostOneOk` (`WireBridge.StrictEntry`) asks that the claims bytes hold no claim, or one
claim no longer than the key's longest lookup message. The aggregator checks the first half itself:
it accepts a child only when its claims are exactly one claim (`AggregatePure.aggrOnlyClaim`) of a
fixed length, `10` words for an IxVM child and `18` for an aggregation child
(`verifyChildDigestWithFloor`). The second half is the per-key check `KeyBounds.claimLenOk` at that
length, which `ix verify`'s key check makes (`ConsumerKeyCheck.consumerKeyCheck`).
`claimsAtMostOneOk_of_onlyClaim` composes the two.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure

/-- **The claims condition from the consumer's one-claim check and the key's claim length.**
Claims that `aggrOnlyClaim` accepts, whose claim has `len` words, under a key related to CertiFRI's
`k` that passes `claimLenOk k len`, pass `claimsAtMostOneOk`. -/
theorem claimsAtMostOneOk_of_onlyClaim {m : SysKey} {k : Cryptix.CertiFRI.P3.Wire.Key}
    (hrel : SysKeyRel m k) {claims : U64ListList} {len : Nat}
    (hone : (AggregatePure.aggrOnlyClaim claims).ok = 1)
    (hlen : u64ListLen (AggregatePure.aggrOnlyClaim claims).claim = len)
    (hkey : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    claimsAtMostOneOk m claims = 1 := by
  have hbound : len ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) := of_decide_eq_true hkey
  rw [← messageLenMax_eq_maxLookupLen hrel] at hbound
  unfold AggregatePure.aggrOnlyClaim at hone hlen
  split at hone
  · rename_i c
    simp only at hlen
    simp only [claimsAtMostOneOk, hlen, hbound, ↓reduceIte]
  · exact absurd hone (by decide)

end WireBridge

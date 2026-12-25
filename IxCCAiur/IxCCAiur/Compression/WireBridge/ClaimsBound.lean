import Ix.Cert.MultiStark.PinnedVerifier

/-! # The claims of a shard: a check CertiFRI makes and the mirror does not (`WireBridge.ClaimsBound`)

The size bounds of an Aiur profile (`Pinned.aiurSizeBounds`) allow one claim per shard
(`Pinned.MAX_SHARD_CLAIMS`), of at most `max 3 (maxLookupLen k)` elements, and
`Profile.pinnedPreambleChecks` rejects any other preamble (`Admissible.preambleCoveredOk`). The
mirror's verifier puts no bound on the number or the length of a shard's claims: `claimsAcc`
folds every claim of a header into the lookup sum, whatever their number.

So the bridge to `verifyBatchBytesPinned` carries `preambleClaimsOk`, the runnable check below,
as a hypothesis. `preambleCoveredOk_two_claims` shows it is not vacuous: a preamble whose one
header carries two claims fails it under every key.
-/

set_option autoImplicit false

namespace WireBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- CertiFRI's size check of a preamble under the key's Aiur profile. -/
def preambleClaimsOk (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest) : Bool :=
  Stark.Admissible.preambleCoveredOk (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds pre

/-- A header of one active circuit with two empty claims. -/
def headerTwoClaims : Stark.ShardHeader Goldilocks Digest :=
  { active := #[true], stage1Commit := default, logDegrees := #[0], claims := #[#[], #[]] }

/-- A preamble of one shard whose header carries two empty claims. -/
def preambleTwoClaims : Stark.BatchPreamble Goldilocks Digest :=
  { headers := #[headerTwoClaims], messages := #[] }

theorem aiurProfile_claims (k : Key) : (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds.claims = 1 := by
  simp only [Ix.Cert.MultiStark.Pinned.aiurProfile, Ix.Cert.MultiStark.Pinned.aiurBounds]
  split <;> rfl

/-- **The claims bound is not implied**: under every key, CertiFRI rejects a preamble whose header
carries two claims. -/
theorem preambleCoveredOk_two_claims (k : Key) : preambleClaimsOk k preambleTwoClaims = false := by
  simp [preambleClaimsOk, Stark.Admissible.preambleCoveredOk, preambleTwoClaims,
    headerTwoClaims, aiurProfile_claims]

end WireBridge

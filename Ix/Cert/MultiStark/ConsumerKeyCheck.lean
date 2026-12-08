import Ix.Cert.MultiStark.FixedTablesCore
import Ix.Cert.MultiStark.KeyBoundsCore

/-! # The key check of a consumer (`Ix.Cert.MultiStark.ConsumerKeyCheck`)

`ix verify` checks a key once per (key, program source, claim length) before trusting a proof
under it: CertiFRI's bundled key checker with the per-key bounds (`FixedTables.programKeyCheck`)
and the claim length of the consumer, the number of words of the one claim the consumer accepts
from a batch proved under the key (`KeyBounds.claimLenOk`): `10` for an IxVM proof, `18` for an
aggregation proof (`MultiStark/MultiStark/Modules/Aggregation.lean`,
`aggr_child_check_env_digest`). With the claim length checked, a batch whose claims bytes hold
that one claim passes CertiFRI's claims bound (`WireBridge.preambleClaimsOk_of_claimsAtMostOne`).
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.ConsumerKeyCheck

/-- The words of the claim the aggregator accepts from an IxVM child. -/
def ixvmClaimLength : Nat := 10

/-- The words of the claim the aggregator accepts from an aggregation child, and of the root
claim. -/
def aggregationClaimLength : Nat := 18

/-- **The key check of a consumer**: `programKeyCheck` on the key and its program's source, and
the consumer's claim length within the key's longest lookup message. -/
def consumerKeyCheck (claimLength : Nat) (keyBytes sourceBytes : ByteArray) : Bool :=
  FixedTables.programKeyCheck keyBytes sourceBytes &&
    match CertiFri.P3.Wire.decodeKey keyBytes with
    | some key => KeyBounds.claimLenOk key claimLength
    | none => false

theorem consumerKeyCheck_spec {claimLength : Nat} {keyBytes sourceBytes : ByteArray}
    (h : consumerKeyCheck claimLength keyBytes sourceBytes = true) :
    FixedTables.programKeyCheck keyBytes sourceBytes = true ∧
      ∃ key, CertiFri.P3.Wire.decodeKey keyBytes = some key ∧
        claimLength ≤ max 3 (Pinned.maxLookupLen key) := by
  unfold consumerKeyCheck at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hk : CertiFri.P3.Wire.decodeKey keyBytes with
  | none => simp [hk] at h2
  | some key =>
    rw [hk] at h2
    exact ⟨key, rfl, of_decide_eq_true h2⟩

end Ix.Cert.MultiStark.ConsumerKeyCheck

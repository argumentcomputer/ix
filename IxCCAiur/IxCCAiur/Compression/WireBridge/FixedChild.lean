import IxCCAiur.Compression.WireBridge.FixedChildEntry
import IxCCAiur.Compression.WireBridge.FixedChildWeak
import IxCCAiur.Compression.WireBridge.FixedChildPolicy
import IxCCAiur.Compression.WireBridge.FixedChildDomain

/-! # Fixed IxVM child verification on bytes

The key check and the child execution use the table derived from the same
bytes. The weak conclusion follows without a degree cap. For the shipped
verifier the caller can check the exact quotient domains or supply the
log-degree test on that proof. This models the child checks separately
from recovering a child execution from an accepting aggregation proof.
-/

set_option autoImplicit false

namespace WireBridge.FixedChild

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23

/-- The key check is reusable across all children of a fixed key. -/
def accepts (kb cb pb : ByteArray) : Bool :=
  match tableFor kb with
  | none => false
  | some tbl => checkEntry tbl kb cb pb

variable {kb cb pb : ByteArray}

theorem run_of_accepts (acc : accepts kb cb pb = true) : Run kb cb pb := by
  unfold accepts at acc
  split at acc
  · contradiction
  · exact (checkEntry_spec acc).1

private theorem pinned_of_upgrade {qlog : Circuit Goldilocks → Nat}
    (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (upgrade : ∀ k, decodeKey kb = some k → keyOk k = true →
      restDerivedBQ (fun _ => 0) kb pb k = true → restDerivedBQ qlog kb pb k = true) :
    verifyBatchBytesPinnedQ qlog kb cb (proofMessagesBytes pb) pb = true := by
  obtain ⟨tbl, k, ht, hk, checks⟩ := checkKey_spec.mp key
  simp only [accepts, ht] at acc
  obtain ⟨r, rows, widths, count⟩ := checkEntry_spec acc
  refine r.pinned hk checks ⟨rows, widths, count⟩ ?_
  simp only [keyChecks, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨hkey, -⟩, -⟩, -⟩, hbounds⟩, -⟩ := checks
  exact upgrade k hk hkey (r.weakRest hk hkey hbounds)

theorem pinnedWeak_of_accepts (key : checkKey kb = true) (acc : accepts kb cb pb = true) :
    verifyBatchBytesPinnedWeak kb cb pb = true :=
  pinned_of_upgrade (qlog := fun _ => 0) key acc fun _ _ _ weak => weak

theorem pinned_of_domain {k : Key} (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (hk : decodeKey kb = some k) (dom : batchQuotientDomainOk k pb = true) :
    verifyBatchBytesPinned kb cb pb = true := by
  rw [verifyBatchBytesPinned_eq_q]
  refine pinned_of_upgrade key acc fun k' hk' _ weak => ?_
  cases Option.some.inj (hk'.symm.trans hk)
  exact restDerivedBQ_strong_of_domain weak dom

theorem pinned_of_log23 (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (deg : batchLogDegLeB 23 pb = true) :
    verifyBatchBytesPinned kb cb pb = true := by
  rw [verifyBatchBytesPinned_eq_q]
  exact pinned_of_upgrade key acc fun _ hk hkey => restDerivedBQ_strong_of_log23 hk hkey deg

/-- info: 'WireBridge.FixedChild.run_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_of_accepts
/-- info: 'WireBridge.FixedChild.pinnedWeak_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedWeak_of_accepts
/-- info: 'WireBridge.FixedChild.pinned_of_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_of_domain
/-- info: 'WireBridge.FixedChild.pinned_of_log23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_of_log23

end WireBridge.FixedChild

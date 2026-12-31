import Ix.Cert.MultiStark.FixedTablesCore
import Ix.Cert.MultiStark.KeyBoundsCore
import Ix.Cert.MultiStark.StarkKey

/-! # The key check of a consumer (`Ix.Cert.MultiStark.ConsumerKeyCheck`)

`ix verify` checks a key once per (key, program source, claim length) before trusting a proof
under it: CertiFRI's bundled key checker with the per-key bounds (`FixedTables.programKeyCheck`)
and the claim length of the consumer, the number of words of the one claim the consumer accepts
from a batch proved under the key (`KeyBounds.claimLenOk`). Protocol v7 checks 18 words for an
IxVM proof and 34 for an aggregation proof (`AggregationV7::aggr_checked_child_digest`).
The length names describe the statement ABI only. A key check on the legacy v6 verifier can
also check the full-width ABI. With the claim length checked, a batch whose claims bytes hold
that one claim passes CertiFRI's claims bound (`WireBridge.preambleClaimsOk_of_claimsAtMostOne`).
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.ConsumerKeyCheck

/-- Protocol v7 leaf channel, entrypoint and the 16 limbs of the full claim digest. -/
def ixvmClaimLengthV7 : Nat := 18

/-- Protocol v7 recursive channel, entrypoint and the full allowed-program and claim digests. -/
def aggregationClaimLengthV7 : Nat := 34

/-- The words of the claim the legacy v6 aggregator accepts from an IxVM child. -/
def ixvmClaimLength : Nat := 10

/-- The words of the claim the legacy v6 aggregator accepts from an aggregation child, and of the root
claim. -/
def aggregationClaimLength : Nat := 18

/-- **The key check of a consumer**: `programKeyCheck` on the key and its program's source, and
the consumer's claim length within the key's longest lookup message. -/
def consumerKeyCheck (claimLength : Nat) (keyBytes sourceBytes : ByteArray) : Bool :=
  FixedTables.programKeyCheck keyBytes sourceBytes &&
    match Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes with
    | some key => KeyBounds.claimLenOk key claimLength
    | none => false

theorem consumerKeyCheck_spec {claimLength : Nat} {keyBytes sourceBytes : ByteArray}
    (h : consumerKeyCheck claimLength keyBytes sourceBytes = true) :
    FixedTables.programKeyCheck keyBytes sourceBytes = true ∧
      ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes = some key ∧
        claimLength ≤ max 3 (Pinned.maxLookupLen key) := by
  unfold consumerKeyCheck at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hk : Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes with
  | none => simp [hk] at h2
  | some key =>
    rw [hk] at h2
    exact ⟨key, rfl, of_decide_eq_true h2⟩

/-- **Key-only consumer check** for the pure-Lean `--ixvm-vk`, `--frontend-vk`, and `--aggr-vk`
paths when no `.ixa` program source is loaded: checks per-key tensor bounds
(`FixedTables.programKeyBoundsOk`), consumer claim length (`KeyBounds.claimLenOk`), absence of
unsegmented ROM pulls (`!Pinned.keyHasUnsegmentedRom`), and `keyChecksPinnedNoFixed` whenever the
key carries no preprocessed fixed traces (`Pinned.noFixedOk`). Keys with preprocessed fixed traces
still require the program's fixed-table source (`consumerKeyCheck`) to recompute the fixed root. -/
def consumerKeyOnlyCheck (claimLength : Nat) (keyBytes : ByteArray) : Bool :=
  FixedTables.programKeyBoundsOk keyBytes &&
    match Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes with
    | some key =>
      KeyBounds.claimLenOk key claimLength &&
        !Pinned.keyHasUnsegmentedRom key &&
        if Pinned.noFixedOk key then
          (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true
        else true
    | none => false

theorem consumerKeyOnlyCheck_spec {claimLength : Nat} {keyBytes : ByteArray}
    (h : consumerKeyOnlyCheck claimLength keyBytes = true) :
    FixedTables.programKeyBoundsOk keyBytes = true ∧
      ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes = some key ∧
        claimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
        Pinned.keyHasUnsegmentedRom key = false ∧
        (Pinned.noFixedOk key = true →
          (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true = true) := by
  unfold consumerKeyOnlyCheck at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hk : Cryptix.CertiFRI.P3.Wire.decodeKey keyBytes with
  | none => simp [hk] at h2
  | some key =>
    rw [hk] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    refine ⟨key, rfl, of_decide_eq_true h2.1.1, h2.1.2, ?_⟩
    intro hnf
    simpa [hnf] using h2.2

/-- Pure Protocol `v7` (`layout 8` / `layout 9`) key-only consumer check for zero-FFI
`--ixvm-vk`, `--frontend-vk`, and `--aggr-vk` verification: enforces full `StarkKey.validateV7WithSystem`
(`CDHZ25` floor, `vkDigest64`, `quotientFits`, `Admissible.pinningOk`, `!systemHasForbiddenMemseg`),
absence of unsegmented ROM pulls (`!systemHasUnsegmentedRom`), and `claimLength ≤ max 3 maxLookupLen`. -/
def consumerKeyOnlyCheckV7 (claimLength : Nat) (keyBytes : ByteArray) : Bool :=
  match Ix.Cert.MultiStark.StarkKey.validateV7WithSystem keyBytes (allowZk := true) with
  | .ok (sys, _) =>
    let maxLookupLen := sys.circuits.foldl (fun acc c =>
      c.lookups.foldl (fun a l => max a l.args.size) acc) 0
    decide (claimLength ≤ max 3 maxLookupLen) &&
      !Ix.Cert.MultiStark.StarkKey.systemHasUnsegmentedRom sys
  | .error _ => false

/-- Dispatching key-only consumer check supporting both Pure Protocol `v7` (layout `8`/`9`) and
legacy `v6` (`layout 7`, preserved for existing theorem suites). -/
def consumerKeyOnlyCheckAuto (claimLength : Nat) (keyBytes : ByteArray) : Bool :=
  if keyBytes.size ≥ 2 && (keyBytes.get! 0 == 8 || keyBytes.get! 0 == 9) && keyBytes.get! 1 == 0 then
    consumerKeyOnlyCheckV7 claimLength keyBytes
  else
    consumerKeyOnlyCheck claimLength keyBytes

/-- info: 'Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheck_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheck_spec

end Ix.Cert.MultiStark.ConsumerKeyCheck

import Ix.Cert.MultiStark.PinnedVerifier
import Cryptix.CertiFRI.P3.KeyChecks

set_option autoImplicit false

/-! # The profile of a segmented batch first hop (`Ix.Cert.ProgramBridge.SegOuterProfile`)

`segOuterVerify_pinned_source_sound_bits_124` holds for any CertiFRI profile of at most `2 ^ 16`
shards that passes the pinned imported key check. This file fixes the profile for a key at the
compact outer preset (`Preset.ultraZk`, list bound `10`), with the bounds the next hop's verifier
admits:

* `segRowsBudget L`: the row budget of a pinned key at list bound `L`, `⌊roundBudget / C(L, 2)⌋`
  (`Pinned.rowsBudget` is the case `L = 5`; the outer-hop verifier enforces the cases `8` and
  `10`, `StarkVerifier::rows_budget_le_preset`);
* `segHopBounds`: `Pinned.aiurSizeBounds` (at most `2 ^ 16` shards, one claim per shard, the
  closure-pair messages) with that row budget and the largest admissible lookup-row budget
  (`Pinned.lookupRowsBudget`, which does not read the list bound);
* `segHopProfile`: the compact multi-arity FRI parameters, those bounds, transparent, stage-1
  pinning;
* `segHopProfile_shards_le`: the hypothesis `hS16` of the theorem at this profile.

The profile is data; whether a key passes `Profile.keyChecksPinnedImported` at it is a Boolean a
run evaluates (`Scripts/CheckHop1SegPins.lean`).
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark

/-- **The row budget of a pinned key at list bound `L`**: `⌊roundBudget / C(L, 2)⌋`, the largest
`rows` for which the round of the pinning point passes `Admissible.pinningOk` at `L`. -/
def segRowsBudget (L : Nat) : Nat := Pinned.roundBudget / (L * (L - 1) / 2)

/-- At `L = 5` it is the row budget of an inner key. -/
theorem segRowsBudget_five : segRowsBudget 5 = Pinned.rowsBudget := rfl

/-- **The bounds of a segmented batch hop at list bound `L`**: the size bounds of an Aiur batch,
the row budget of `L`, and the largest admissible lookup-row budget of the system. -/
def segHopBounds (key : Key) (sys : System Goldilocks Digest) (L : Nat) : BatchBounds :=
  { Pinned.aiurSizeBounds key with
    rows := segRowsBudget L
    lookupRows := Pinned.lookupRowsBudget sys (Pinned.aiurSizeBounds key) }

/-- **The profile of a segmented batch hop at the compact outer preset** (`Preset.ultraZk`):
`FriParams.ultraCompact400KBZk`, `segHopBounds` at the preset's list bound `10`, transparent
proofs, stage-1 pinning, no statement checks, inactive fixed tables admitted. -/
def segHopProfile (key : Key) (sys : System Goldilocks Digest) : Profile where
  fri := FriParams.ultraCompact400KBZk
  bounds := segHopBounds key sys Preset.ultraZk.listBound
  listSize := Preset.ultraZk.listBound
  zk := false
  rejectInactivePreprocessed := false
  stage1Pinning := true
  statementChecks := false

theorem segHopProfile_shards (key : Key) (sys : System Goldilocks Digest) :
    (segHopProfile key sys).bounds.shards = 2 ^ 16 := rfl

/-- The shard hypothesis of `segOuterVerify_pinned_source_sound_bits_124` at the profile. -/
theorem segHopProfile_shards_le (key : Key) (sys : System Goldilocks Digest) :
    (segHopProfile key sys).bounds.shards ≤ 2 ^ 16 :=
  Nat.le_of_eq (segHopProfile_shards key sys)

/-- info: 'Ix.Cert.ProgramBridge.segHopProfile_shards_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms segHopProfile_shards_le

end Ix.Cert.ProgramBridge

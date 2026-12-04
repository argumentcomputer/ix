import IxCCAiur.Compression.AggrRangeEntry
import IxCCAiur.Compression.AggregateSpec

open StarkWire AggregatePure

namespace AggrStreamEntry

private theorem rangeBranch (ad od : Digest32Words) (w : AggrStepWitness) (hs : w.shape = 10) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapeRangeLeaf 1 (parseAllowedBlob ad w.allowedBytes).val od w) := by
  simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs,
    show (10 == 0) = false from rfl, show (10 == 1) = false from rfl,
    show (10 == 2) = false from rfl, show (10 == 3) = false from rfl,
    show (10 == 4) = false from rfl, show (10 == 5) = false from rfl,
    show (10 == 6) = false from rfl, show (10 == 7) = false from rfl,
    show (10 == 8) = false from rfl, show (10 == 9) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem guardAccepts (tag fit : Bool) (result : Nat) :
    (if tag && fit then result else 0) = 1 ↔ tag = true ∧ fit = true ∧ result = 1 := by
  cases tag <;> cases fit <;> simp

theorem verifyRangeLeaf_accepts (ad od : Digest32Words)
    (allowed hint vk output preamble shards : ByteList) :
    verifyRangeLeaf ad od allowed hint vk output preamble shards = 1 ↔
      hint = .cons 10 .nil ∧ rangeStreamsFit allowed vk output preamble shards = true ∧
        verifyAggregateStep ad od (rangeWitness allowed vk output preamble shards) = 1 := by
  let w := rangeWitness allowed vk output preamble shards
  have hstep := rangeBranch ad od w (by rfl)
  let pa := parseAllowedBlob ad allowed
  have guard := guardAccepts (rangeHint hint) (rangeStreamsFit allowed vk output preamble shards)
    (if pa.ok == 0 then 0 else verifyShapeRangeLeaf 1 pa.val od w)
  constructor
  · intro h
    obtain ⟨ht, hf, hr⟩ := guard.mp h
    exact ⟨(rangeHint_iff hint).mp ht, hf, hstep.trans hr⟩
  · rintro ⟨ht, hf, hr⟩
    exact guard.mpr ⟨(rangeHint_iff hint).mpr ht, hf, hstep.symm.trans hr⟩

/-- Acceptance also passes the complete structured aggregation entry, including
its byte length and canonicality checks on both child slots and the range streams. -/
theorem verifyRangeLeaf_full {ad od : Digest32Words}
    {allowed hint vk output preamble shards : ByteList}
    (h : verifyRangeLeaf ad od allowed hint vk output preamble shards = 1) :
    VerifierEntries.verifyAggregation ad od (rangeWitness allowed vk output preamble shards) = 1 := by
  obtain ⟨_, hfit, hstep⟩ :=
    (verifyRangeLeaf_accepts ad od allowed hint vk output preamble shards).mp h
  simp only [rangeStreamsFit, Bool.and_eq_true] at hfit
  have hstreams : VerifierEntries.streamsFit vk preamble shards = true := hfit.2
  apply (VerifierEntries.verifyAggregation_accepts ad od _).mpr
  exact ⟨hstreams, hstep⟩

/-- The same two public digests and the five data streams determine an accepted
aggregation step. Its shape-10 postcondition covers the full interval and residual. -/
theorem verifyRangeLeaf_sound {ad od : Digest32Words}
    {allowed hint vk output preamble shards : ByteList}
    (h : verifyRangeLeaf ad od allowed hint vk output preamble shards = 1) :
    hint = .cons 10 .nil ∧
      AggregateSpec.AggregateStepAccepted ad od (rangeWitness allowed vk output preamble shards) := by
  obtain ⟨ht, _, hstep⟩ :=
    (verifyRangeLeaf_accepts ad od allowed hint vk output preamble shards).mp h
  exact ⟨ht, AggregateSpec.verifyAggregateStep_sound hstep⟩

/-- info: 'AggrStreamEntry.verifyRangeLeaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRangeLeaf_sound

end AggrStreamEntry

import IxCCAiur.Compression.AggrWrapEntry
import IxCCAiur.Compression.AggregateSpec

open StarkWire AggregatePure

namespace AggrWrapEntry

private theorem wrapBranch (ad od : Digest32Words) (w : AggrStepWitness)
    (kind : Nat) (hkind : kind = 0 ∨ kind = 1) (hs : w.shape = kind) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapeWrap 1 kind (parseAllowedBlob ad w.allowedBytes).val ad od w) := by
  rcases hkind with rfl | rfl
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, beq_self_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, show (1 == 0) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem guardAccepts (tag fit : Bool) (result : Nat) :
    (if tag && fit then result else 0) = 1 ↔ tag = true ∧ fit = true ∧ result = 1 := by
  cases tag <;> cases fit <;> simp

theorem verifyWrap_accepts (kind : Nat) (hkind : kind = 0 ∨ kind = 1)
    (ad od : Digest32Words) (allowed hint key claims proof : ByteList) :
    verifyWrap kind ad od allowed hint key claims proof = 1 ↔
      hint = .cons kind .nil ∧ streamsFit allowed key claims proof = true ∧
        verifyAggregateStep ad od (childWitness kind allowed key claims proof) = 1 := by
  have enabled : (kind == 0 || kind == 1) = true := by
    rcases hkind with rfl | rfl <;> rfl
  unfold verifyWrap
  rw [enabled, Bool.true_and]
  let w := childWitness kind allowed key claims proof
  have hstep := wrapBranch ad od w kind hkind (by rfl)
  let pa := parseAllowedBlob ad allowed
  have guard := guardAccepts (hintIs kind hint) (streamsFit allowed key claims proof)
    (if pa.ok == 0 then 0 else verifyShapeWrap 1 kind pa.val ad od w)
  constructor
  · intro h
    obtain ⟨ht, hf, hr⟩ := guard.mp h
    exact ⟨(hintIs_iff kind hint).mp ht, hf, hstep.trans hr⟩
  · rintro ⟨ht, hf, hr⟩
    exact guard.mpr ⟨(hintIs_iff kind hint).mpr ht, hf, hstep.symm.trans hr⟩

theorem supported_of_accepted {kind : Nat} {ad od : Digest32Words}
    {allowed hint key claims proof : ByteList} (h : verifyWrap kind ad od allowed hint key claims proof = 1) :
    kind = 0 ∨ kind = 1 := by
  by_contra hn
  obtain ⟨h0, h1⟩ := not_or.mp hn
  have disabled : (kind == 0 || kind == 1) = false := by simp [h0, h1]
  simp only [verifyWrap, disabled, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one] at h

/-- Each specialized wrap verifies a genuine child at the original security floor
and passes both the structured aggregation entry and its semantic postcondition. -/
theorem verifyWrap_sound {kind : Nat} {ad od : Digest32Words}
    {allowed hint key claims proof : ByteList} (h : verifyWrap kind ad od allowed hint key claims proof = 1) :
    let w := childWitness kind allowed key claims proof
    hint = .cons kind .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w := by
  dsimp only
  obtain ⟨ht, hf, hs⟩ := (verifyWrap_accepts kind (supported_of_accepted h) ad od allowed hint key claims proof).mp h
  simp only [streamsFit, Bool.and_eq_true] at hf
  refine ⟨ht, (VerifierEntries.verifyAggregation_accepts _ _ _).mpr ⟨?_, hs⟩,
    AggregateSpec.verifyAggregateStep_sound hs⟩
  change ((VerifierEntries.streamsFit key claims proof && true) && true) = true
  rw [hf.2]
  rfl

/-- info: 'AggrWrapEntry.verifyWrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyWrap_sound

end AggrWrapEntry

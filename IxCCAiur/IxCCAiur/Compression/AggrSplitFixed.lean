import IxCCAiur.Compression.AggrSplit
import IxCCAiur.Compression.FixedIxvmPure

/-!
# Split-Envelope Aggregation Entry Specialized to a Fixed `IxVM` Verifying Key (`AggrSplitFixed`)

Combines `AggrSplit`'s split-channel envelope ABI (`envelope, k0, c0, p0, k1, c1, p1`) with
`FixedIxvmPure`'s table-backed `kind = 0` (`IxVM`) verifying-key specialization:

- Every `kind = 0` child and range step (Shapes `0, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14, 17`-bridge,
  `18`) verifies against `fk : FixedKeyBox` without reading `k0`/`k1`/`rangeVkBytes`, asserting
  `ap.ixvmVkDigest == fkDigest fk`.
- Every `kind = 1` (`ix_aggr`) child and Shape `17` external proof stays on the dynamic verifier
  path; on Shape `9` (`1, 1` structural pair join), an empty `k1` aliases `k0` and dispatches
  directly to `FastBoolFacts.verifyShapePairStructuralSameVkBody` without scanning `byteListEq8`.
- `verify_sound_ofBytes` lifts acceptance directly to `AggregateSpec.AggregateStepAccepted` under
  standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire AggregatePure FastBoolFacts FixedIxvmPure AggrSplit

namespace AggrSplitFixed

/-- Shared-VK Shape 9 fast path when `k1 = .nil` aliases `k0`. -/
@[circuit_noinline]
def verifyShape9SameVk (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 p0 c1 p1 : ByteList) : Nat :=
  let pa := parseAllowedBlob a w.allowedBytes
  if pa.ok == 0 then 0
  else verifyShapePairStructuralSameVkBody 1 1 1 pa.val a c (withChildren w k0 c0 p0 k0 c1 p1)

/-- Split-envelope aggregation verifier specialized to `fk : FixedKeyBox` for `kind = 0`. -/
@[circuit_noinline]
def verify (fk : FixedKeyBox) (a c : Digest32Words)
    (envelope k0 c0 p0 k1 c1 p1 : ByteList) : Nat :=
  match AggrEnvelope.decodeChecked envelope with
  | .none => 0
  | .some w =>
    if childrenEmpty w then
      match k1 with
      | .nil =>
        if w.shape == 9 then verifyShape9SameVk a c w k0 c0 p0 c1 p1
        else verifyAggregateStepFixed fk a c (withChildren w k0 c0 p0 k0 c1 p1)
      | .cons _ _ =>
        verifyAggregateStepFixed fk a c (withChildren w k0 c0 p0 k1 c1 p1)
    else 0

private theorem verifyShape9SameVk_eq (vkBytes : ByteList)
    (a c : Digest32Words) (w : AggrStepWitness) (h9 : w.shape = 9)
    (k0 c0 p0 c1 p1 : ByteList) :
    verifyShape9SameVk a c w k0 c0 p0 c1 p1 =
      AggregatePure.verifyAggregateStep a c
        (withFixedIxvmVk (withChildren w k0 c0 p0 k0 c1 p1) vkBytes) := by
  have h1 := verifyAggregateStepSameVk_eq a c (withChildren w k0 c0 p0 k0 c1 p1) rfl
  have hShape : (withChildren w k0 c0 p0 k0 c1 p1).shape = 9 := h9
  have hFix : withFixedIxvmVk (withChildren w k0 c0 p0 k0 c1 p1) vkBytes =
      withChildren w k0 c0 p0 k0 c1 p1 := by
    unfold withFixedIxvmVk
    simp only [hShape, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hFix, h1]
  unfold verifyShape9SameVk verifyAggregateStepSameVk
  simp only [withChildren, h9, Nat.reduceBEq, beq_self_eq_true, Bool.or_true, Bool.false_eq_true,
    ↓reduceIte]

private theorem withFixedIxvmVk_streamFits (w : AggrStepWitness) (vkBytes : ByteList)
    (hW : VerifierEntries.aggrStreamsFit w = true)
    (hVk : VerifierEntries.streamFits vkBytes VerifierEntries.streamLimit = true) :
    VerifierEntries.aggrStreamsFit (withFixedIxvmVk w vkBytes) = true := by
  simp only [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
    VerifierEntries.streamsFit, Bool.and_eq_true] at hW
  unfold withFixedIxvmVk; dsimp only
  cases (w.shape == 0)
  · cases (w.shape == 2 || w.shape == 6 || w.shape == 13)
    · cases (w.shape == 3 || w.shape == 7)
      · cases (w.shape == 4 || w.shape == 8 || w.shape == 14)
        · cases (w.shape == 10 || w.shape == 12)
          · cases (w.shape == 17)
            · cases (w.shape == 18)
              · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
                  VerifierEntries.streamsFit, hW]
              · cases (w.auxKind0 == 0) <;> cases (w.auxKind1 == 0) <;>
                  simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
                    VerifierEntries.streamsFit, hW, hVk]
            · cases (w.auxKind0 == 0) <;>
                simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
                  VerifierEntries.streamsFit, hW, hVk]
          · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
              VerifierEntries.streamsFit, hW, hVk]
        · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
            VerifierEntries.streamsFit, hW, hVk]
      · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
          VerifierEntries.streamsFit, hW, hVk]
    · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
        VerifierEntries.streamsFit, hW, hVk]
  · simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
      VerifierEntries.streamsFit, hW, hVk]

/-- Soundness of `AggrSplitFixed.verify` for bounded `DirectEntryOrd` byte-list inputs
(`length < 2^32`) against any admissible pinned `IxVM` verifying key `ixvmVkBytes`. -/
theorem verify_sound_ofBytes {ixvmVkBytes : List UInt8} {sys : SysKey}
    (hVkLen : ixvmVkBytes.length < 2 ^ 32)
    (hSys : readSystem (WireBridge.ofBytes ixvmVkBytes) = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    {a c : Digest32Words} {env k0 c0 p0 k1 c1 p1 : List UInt8}
    (hk0 : k0.length < 2 ^ 32) (hc0 : c0.length < 2 ^ 32) (hp0 : p0.length < 2 ^ 32)
    (hk1 : k1.length < 2 ^ 32) (hc1 : c1.length < 2 ^ 32) (hp1 : p1.length < 2 ^ 32)
    (accepted : verify (FixedKeyBox.ofVkBytes (WireBridge.ofBytes ixvmVkBytes) sys) a c
      (WireBridge.ofBytes env) (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
      (WireBridge.ofBytes p0) (WireBridge.ofBytes k1) (WireBridge.ofBytes c1)
      (WireBridge.ofBytes p1) = 1) :
    let k1Eff := effectiveChild1Vk (WireBridge.ofBytes k0) (WireBridge.ofBytes k1)
    ∃ w, AggrEnvelope.decode (WireBridge.ofBytes env) = some w ∧ childrenEmpty w = true ∧
      let wEff := withFixedIxvmVk
        (withChildren w (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
          (WireBridge.ofBytes p0) k1Eff (WireBridge.ofBytes c1) (WireBridge.ofBytes p1))
        (WireBridge.ofBytes ixvmVkBytes)
      VerifierEntries.aggrStreamsFit wEff = true ∧
      AggregateSpec.AggregateStepAccepted a c wEff := by
  dsimp only
  unfold verify at accepted
  cases h : AggrEnvelope.decodeChecked (WireBridge.ofBytes env) with
  | none => simp [h] at accepted
  | some w =>
    by_cases he : childrenEmpty w = true
    · simp only [h, he, ite_true] at accepted
      have hfit := AggrEnvelope.decodeChecked_fits _ w h
      simp only [VerifierEntries.aggrStreamsFit, Bool.and_eq_true] at hfit
      have hk1EffFit :
          VerifierEntries.streamFits (effectiveChild1Vk (WireBridge.ofBytes k0) (WireBridge.ofBytes k1))
            VerifierEntries.streamLimit = true := by
        cases h1 : WireBridge.ofBytes k1 with
        | nil =>
          simp only [effectiveChild1Vk]
          exact streamFits_ofBytes_lt hk0
        | cons _ _ =>
          simp only [effectiveChild1Vk, ← h1]
          exact streamFits_ofBytes_lt hk1
      have hBaseFit :
          VerifierEntries.aggrStreamsFit
            (withChildren w (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
              (WireBridge.ofBytes p0)
              (effectiveChild1Vk (WireBridge.ofBytes k0) (WireBridge.ofBytes k1))
              (WireBridge.ofBytes c1) (WireBridge.ofBytes p1)) = true := by
        simp only [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
          withChildren, Bool.and_eq_true, hfit.2, and_true]
        simp only [VerifierEntries.streamsFit, Bool.and_eq_true,
          streamFits_ofBytes_lt hk0, streamFits_ofBytes_lt hc0, streamFits_ofBytes_lt hp0,
          hk1EffFit, streamFits_ofBytes_lt hc1, streamFits_ofBytes_lt hp1, and_self]
      have haccStep :
          AggregatePure.verifyAggregateStep a c
            (withFixedIxvmVk
              (withChildren w (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
                (WireBridge.ofBytes p0)
                (effectiveChild1Vk (WireBridge.ofBytes k0) (WireBridge.ofBytes k1))
                (WireBridge.ofBytes c1) (WireBridge.ofBytes p1))
              (WireBridge.ofBytes ixvmVkBytes)) = 1 := by
        cases h1 : WireBridge.ofBytes k1 with
        | nil =>
          simp only [h1] at accepted
          simp only [effectiveChild1Vk]
          by_cases h9 : (w.shape == 9) = true
          · simp only [h9, ↓reduceIte] at accepted
            rw [verifyShape9SameVk_eq (WireBridge.ofBytes ixvmVkBytes) a c w
              (beq_iff_eq.mp h9)] at accepted
            exact accepted
          · simp only [h9, Bool.false_eq_true, ↓reduceIte] at accepted
            rw [verifyAggregateStepFixed_eq (WireBridge.ofBytes ixvmVkBytes) sys hSys hAdm] at accepted
            exact accepted
        | cons _ _ =>
          simp only [h1] at accepted
          simp only [effectiveChild1Vk, ← h1]
          rw [verifyAggregateStepFixed_eq (WireBridge.ofBytes ixvmVkBytes) sys hSys hAdm, ← h1] at accepted
          exact accepted
      refine ⟨w, by simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption], he,
        withFixedIxvmVk_streamFits _ _ hBaseFit (streamFits_ofBytes_lt hVkLen),
        AggregateSpec.verifyAggregateStep_sound haccStep⟩
    · simp [h, he] at accepted

/-- info: 'AggrSplitFixed.verify_sound_ofBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_sound_ofBytes

end AggrSplitFixed

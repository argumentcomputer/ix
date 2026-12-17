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
  path (optionally skipping `analyzeVkCircuitsV2` when a precomputed `self_vk_adm` trailer is
  appended to `allowedBytes`); on Shape `9` (`1, 1` structural pair join), an empty `k1` aliases
  `k0` and dispatches directly to `FastBoolFacts.verifyShapePairStructuralSameVkBodyWithSelfAdm`
  without scanning `byteListEq8`.
- `verify_sound_ofBytes` (80-byte blob) and `verify_sound_ofBytes_selfAdm` (optional trailer) lift
  acceptance under standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire AggregatePure FastBoolFacts FixedIxvmPure AggrSplit

namespace AggrSplitFixed

/-- Shared-VK Shape 9 fast path when `k1 = .nil` aliases `k0`. -/
@[circuit_noinline]
def verifyShape9SameVk (a c : Digest32Words) (w : AggrStepWitness)
    (k0 c0 p0 c1 p1 : ByteList) : Nat :=
  let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
  if pa.ok == 0 then 0
  else verifyShapePairStructuralSameVkBodyWithSelfAdm 1 1 1 pa.val pa.selfAdm a c
    (withChildren w k0 c0 p0 k0 c1 p1)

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
        else verifyAggregateStepFixedWithSelfAdm fk a c (withChildren w k0 c0 p0 k0 c1 p1)
      | .cons _ _ =>
        verifyAggregateStepFixedWithSelfAdm fk a c (withChildren w k0 c0 p0 k1 c1 p1)
    else 0

private theorem byteListEq8_refl : ∀ a : ByteList, byteListEq8 a a = true
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ ra))))))) => by
    simp only [byteListEq8, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact byteListEq8_refl ra
  | .nil => rfl
  | .cons _ .nil => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ .nil) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ .nil)) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) => by
    simp [byteListEq8, byteListEq1]

private theorem verifyShapePairStructuralSameVkBody_eq_spec
    (enforceFloor k : Nat) (ap : AllowedParams) (a c : Digest32Words) (w : AggrStepWitness)
    (hSame : w.child0.vkBytes = w.child1.vkBytes) :
    verifyShapePairStructuralSameVkBody enforceFloor k k ap a c w =
      AggregatePure.verifyShapePairStructural enforceFloor k k ap a c w := by
  rw [verifyShapePairStructural_eq_shared_vk]
  unfold verifyShapePairStructuralSharedVk
  simp only [beq_self_eq_true, Bool.true_and, hSame, byteListEq8_refl, ↓reduceIte]

private theorem withFixedIxvmVk_allowedBytes (w : AggrStepWitness) (vkBytes : ByteList) :
    (withFixedIxvmVk w vkBytes).allowedBytes = w.allowedBytes := by
  unfold withFixedIxvmVk
  repeat (first | split | rfl)

private theorem verifyShape9SameVk_eq_body (vkBytes : ByteList)
    (a c : Digest32Words) (w : AggrStepWitness) (h9 : w.shape = 9)
    (k0 c0 p0 c1 p1 : ByteList)
    (hSelf : SelfAdmSound (parseAllowedBlobWithSelfAdm a w.allowedBytes).val.selfVkDigest
      (parseAllowedBlobWithSelfAdm a w.allowedBytes).selfAdm) :
    verifyShape9SameVk a c w k0 c0 p0 c1 p1 =
      let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
      if pa.ok == 0 then 0
      else verifyAggregateStepBodySpec 1 pa.val a c
        (withFixedIxvmVk (withChildren w k0 c0 p0 k0 c1 p1) vkBytes) := by
  have hFix : withFixedIxvmVk (withChildren w k0 c0 p0 k0 c1 p1) vkBytes =
      withChildren w k0 c0 p0 k0 c1 p1 := by
    unfold withFixedIxvmVk
    simp only [withChildren, h9, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hFix]
  unfold verifyShape9SameVk verifyAggregateStepBodySpec
  dsimp only
  by_cases hpa : ((parseAllowedBlobWithSelfAdm a w.allowedBytes).ok == 0) = true
  · simp only [hpa, ↓reduceIte]
  · simp only [hpa, withChildren, h9, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [verifyShapePairStructuralSameVkBodyWithSelfAdm_eq 1 1 1 _ _ hSelf]
    exact verifyShapePairStructuralSameVkBody_eq_spec 1 1 _ a c _ rfl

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

private theorem verify_sound_ofBytes_core {ixvmVkBytes : List UInt8} {sys : SysKey}
    (hVkLen : ixvmVkBytes.length < 2 ^ 32)
    (hSys : readSystem (WireBridge.ofBytes ixvmVkBytes) = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    {a c : Digest32Words} {env k0 c0 p0 k1 c1 p1 : List UInt8}
    (hk0 : k0.length < 2 ^ 32) (hc0 : c0.length < 2 ^ 32) (hp0 : p0.length < 2 ^ 32)
    (hk1 : k1.length < 2 ^ 32) (hc1 : c1.length < 2 ^ 32) (hp1 : p1.length < 2 ^ 32)
    (hSelf : ∀ w, AggrEnvelope.decode (WireBridge.ofBytes env) = some w →
      let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
      pa.ok = 1 → SelfAdmSound pa.val.selfVkDigest pa.selfAdm)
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
      let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
      VerifierEntries.aggrStreamsFit wEff = true ∧
      pa.ok = 1 ∧
      packDigest (blake3HashBytes w.allowedBytes) = a ∧
      verifyAggregateStepBodySpec 1 pa.val a c wEff = 1 ∧
      (byteListLen w.allowedBytes = 80 → AggregateSpec.AggregateStepAccepted a c wEff) := by
  dsimp only
  unfold verify at accepted
  cases h : AggrEnvelope.decodeChecked (WireBridge.ofBytes env) with
  | none => simp [h] at accepted
  | some w =>
    by_cases he : childrenEmpty w = true
    · simp only [h, he, ite_true] at accepted
      have hDec : AggrEnvelope.decode (WireBridge.ofBytes env) = some w := by
        simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption]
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
      have hpaNe : ((parseAllowedBlobWithSelfAdm a w.allowedBytes).ok == 0) = false := by
        by_contra hpa0
        have hpa0' : ((parseAllowedBlobWithSelfAdm a w.allowedBytes).ok == 0) = true :=
          Bool.eq_true_of_not_eq_false hpa0
        cases h1 : WireBridge.ofBytes k1 with
        | nil =>
          simp only [h1] at accepted
          by_cases h9 : (w.shape == 9) = true
          · simp only [h9, ↓reduceIte, verifyShape9SameVk, hpa0'] at accepted
            exact absurd accepted (by decide)
          · simp only [h9, Bool.false_eq_true, ↓reduceIte, verifyAggregateStepFixedWithSelfAdm,
              withChildren, hpa0'] at accepted
            exact absurd accepted (by decide)
        | cons _ _ =>
          simp only [h1, verifyAggregateStepFixedWithSelfAdm, withChildren, hpa0',
            ↓reduceIte] at accepted
          exact absurd accepted (by decide)
      have hpa1 : (parseAllowedBlobWithSelfAdm a w.allowedBytes).ok = 1 :=
        (parseAllowedBlobWithSelfAdm_ok_01 a w.allowedBytes).resolve_left fun h0 => by
          rw [h0] at hpaNe; exact absurd hpaNe (by decide)
      have hSelfW := hSelf w hDec hpa1
      have hDig := parseAllowedBlobWithSelfAdm_digest hpa1
      have hBody :
          verifyAggregateStepBodySpec 1 (parseAllowedBlobWithSelfAdm a w.allowedBytes).val a c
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
            rw [verifyShape9SameVk_eq_body (WireBridge.ofBytes ixvmVkBytes) a c w
              (beq_iff_eq.mp h9) _ _ _ _ _ hSelfW] at accepted
            simpa only [hpaNe, Bool.false_eq_true, ↓reduceIte] using accepted
          · simp only [h9, Bool.false_eq_true, ↓reduceIte, verifyAggregateStepFixedWithSelfAdm,
              withChildren, hpaNe, ↓reduceIte] at accepted
            rw [verifyAggregateStepBodyFixedWithSelfAdm_eq (WireBridge.ofBytes ixvmVkBytes) sys
              hSys hAdm 1 _ _ hSelfW] at accepted
            exact accepted
        | cons _ _ =>
          simp only [h1, verifyAggregateStepFixedWithSelfAdm, withChildren, hpaNe,
            Bool.false_eq_true, ↓reduceIte] at accepted
          simp only [effectiveChild1Vk, ← h1]
          rw [verifyAggregateStepBodyFixedWithSelfAdm_eq (WireBridge.ofBytes ixvmVkBytes) sys
            hSys hAdm 1 _ _ hSelfW, ← h1] at accepted
          exact accepted
      refine ⟨w, hDec, he, withFixedIxvmVk_streamFits _ _ hBaseFit (streamFits_ofBytes_lt hVkLen),
        hpa1, hDig, hBody, ?_⟩
      intro h80
      apply AggregateSpec.verifyAggregateStep_sound
      unfold AggregatePure.verifyAggregateStep
      rw [verifyAggregateStepWithFloor_eq_body]
      dsimp only
      have hAllowEq : (withFixedIxvmVk
          (withChildren w (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
            (WireBridge.ofBytes p0)
            (effectiveChild1Vk (WireBridge.ofBytes k0) (WireBridge.ofBytes k1))
            (WireBridge.ofBytes c1) (WireBridge.ofBytes p1))
          (WireBridge.ofBytes ixvmVkBytes)).allowedBytes = w.allowedBytes :=
        withFixedIxvmVk_allowedBytes _ _
      have hExt := parseAllowedBlobWithSelfAdm_eq_of_len80 a w.allowedBytes h80
      have hOk80 : (parseAllowedBlob a w.allowedBytes).ok = 1 := by
        have := congrArg ParseAllowedSelfAdmOut.ok hExt
        dsimp only at this; omega
      have hVal80 : (parseAllowedBlob a w.allowedBytes).val =
          (parseAllowedBlobWithSelfAdm a w.allowedBytes).val := by
        exact (congrArg ParseAllowedSelfAdmOut.val hExt).symm
      rw [hAllowEq, hOk80, hVal80]
      exact hBody
    · simp [h, he] at accepted

/-- Soundness of `AggrSplitFixed.verify` for bounded `DirectEntryOrd` byte-list inputs
(`length < 2^32`) against any admissible pinned `IxVM` verifying key `ixvmVkBytes`, with an
optional precomputed `self_vk_adm` trailer bound to `selfVkBytes` by the outer verifier. -/
theorem verify_sound_ofBytes_selfAdm {ixvmVkBytes : List UInt8} {sys : SysKey}
    (hVkLen : ixvmVkBytes.length < 2 ^ 32)
    (hSys : readSystem (WireBridge.ofBytes ixvmVkBytes) = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    {selfVkBytes : List UInt8} {selfSys : SysKey}
    (hSelfSys : readSystem (WireBridge.ofBytes selfVkBytes) = { ok := 1, val := selfSys, rest := .nil })
    {a c : Digest32Words} {env k0 c0 p0 k1 c1 p1 : List UInt8}
    (hk0 : k0.length < 2 ^ 32) (hc0 : c0.length < 2 ^ 32) (hp0 : p0.length < 2 ^ 32)
    (hk1 : k1.length < 2 ^ 32) (hc1 : c1.length < 2 ^ 32) (hp1 : p1.length < 2 ^ 32)
    (hSelfAdm : ∀ w, AggrEnvelope.decode (WireBridge.ofBytes env) = some w →
      let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
      pa.ok = 1 → ∀ adm, pa.selfAdm = .some adm →
        pa.val.selfVkDigest = packDigest (blake3HashBytes (WireBridge.ofBytes selfVkBytes)) ∧
        adm = analyzeVkCircuitsV2 selfSys.circuits true)
    (hSelfBind : ∀ vkBytes,
      packDigest (blake3HashBytes vkBytes) =
        packDigest (blake3HashBytes (WireBridge.ofBytes selfVkBytes)) →
      vkBytes = WireBridge.ofBytes selfVkBytes)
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
      let pa := parseAllowedBlobWithSelfAdm a w.allowedBytes
      VerifierEntries.aggrStreamsFit wEff = true ∧
      pa.ok = 1 ∧
      packDigest (blake3HashBytes w.allowedBytes) = a ∧
      verifyAggregateStepBodySpec 1 pa.val a c wEff = 1 ∧
      (byteListLen w.allowedBytes = 80 → AggregateSpec.AggregateStepAccepted a c wEff) := by
  refine verify_sound_ofBytes_core hVkLen hSys hAdm hk0 hc0 hp0 hk1 hc1 hp1 ?_ accepted
  intro w hDec pa hpa1
  dsimp only [pa] at hpa1 ⊢
  unfold SelfAdmSound
  cases hS : (parseAllowedBlobWithSelfAdm a w.allowedBytes).selfAdm with
  | none => trivial
  | some adm =>
    intro vkBytes hdig _
    obtain ⟨hselfDig, hadmEq⟩ := hSelfAdm w hDec hpa1 adm hS
    have hvkEq := hSelfBind vkBytes (hdig.trans hselfDig)
    rw [hvkEq, hSelfSys]
    exact hadmEq

/-- Soundness of `AggrSplitFixed.verify` for bounded `DirectEntryOrd` byte-list inputs
(`length < 2^32`) with a standard 80-byte allowed-identity blob against any admissible pinned
`IxVM` verifying key `ixvmVkBytes`. -/
theorem verify_sound_ofBytes {ixvmVkBytes : List UInt8} {sys : SysKey}
    (hVkLen : ixvmVkBytes.length < 2 ^ 32)
    (hSys : readSystem (WireBridge.ofBytes ixvmVkBytes) = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    {a c : Digest32Words} {env k0 c0 p0 k1 c1 p1 : List UInt8}
    (hk0 : k0.length < 2 ^ 32) (hc0 : c0.length < 2 ^ 32) (hp0 : p0.length < 2 ^ 32)
    (hk1 : k1.length < 2 ^ 32) (hc1 : c1.length < 2 ^ 32) (hp1 : p1.length < 2 ^ 32)
    (hLen80 : ∀ w, AggrEnvelope.decode (WireBridge.ofBytes env) = some w →
      byteListLen w.allowedBytes = 80)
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
  obtain ⟨w, hDec, he, hFit, _, _, _, hAcc80⟩ :=
    verify_sound_ofBytes_core hVkLen hSys hAdm hk0 hc0 hp0 hk1 hc1 hp1 (by
      intro w hDec pa _
      dsimp only [pa]
      rw [parseAllowedBlobWithSelfAdm_eq_of_len80 a w.allowedBytes (hLen80 w hDec)]
      trivial) accepted
  exact ⟨w, hDec, he, hFit, hAcc80 (hLen80 w hDec)⟩

/-- info: 'AggrSplitFixed.verify_sound_ofBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_sound_ofBytes

/-- info: 'AggrSplitFixed.verify_sound_ofBytes_selfAdm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_sound_ofBytes_selfAdm

end AggrSplitFixed

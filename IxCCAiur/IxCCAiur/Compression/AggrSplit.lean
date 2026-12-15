import IxCCAiur.Compression.AggrEnvelopeSound
import IxCCAiur.Compression.WireBridge.Prim

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrSplit

def emptyChild : ChildProofWitness := { vkBytes := .nil, claimsBytes := .nil, proofBytes := .nil }

@[circuit_inline]
def childrenEmpty (w : AggrStepWitness) : Bool :=
  w.child0 == emptyChild && w.child1 == emptyChild

def withChildren (w : AggrStepWitness) (k0 c0 p0 k1 c1 p1 : ByteList) : AggrStepWitness :=
  { w with child0 := ⟨k0, c0, p0⟩, child1 := ⟨k1, c1, p1⟩ }

@[circuit_noinline]
def verify (a c : Digest32Words) (envelope k0 c0 p0 k1 c1 p1 : ByteList) : Nat :=
  match AggrEnvelope.decodeChecked envelope with
  | .none => 0
  | .some w =>
    if childrenEmpty w then
      verifyAggregateStep a c { w with child0 := ⟨k0, c0, p0⟩, child1 := ⟨k1, c1, p1⟩ }
    else 0

theorem verify_accepts (a c : Digest32Words) (envelope k0 c0 p0 k1 c1 p1 : ByteList) :
    verify a c envelope k0 c0 p0 k1 c1 p1 = 1 ↔
      ∃ w, AggrEnvelope.decode envelope = some w ∧ childrenEmpty w = true ∧
        verifyAggregateStep a c (withChildren w k0 c0 p0 k1 c1 p1) = 1 := by
  unfold verify withChildren
  cases h : AggrEnvelope.decodeChecked envelope with
  | none => simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption]
  | some w =>
    by_cases he : childrenEmpty w = true
    · simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption, he]
    · simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption, he]

theorem canonicalBytes_ofBytes : ∀ bs : List UInt8, VerifierEntries.canonicalBytes (WireBridge.ofBytes bs)
  | [] => trivial
  | b :: rest => ⟨b.toNat_lt, canonicalBytes_ofBytes rest⟩

theorem streamFits_ofBytes_lt {bs : List UInt8} (h : bs.length < 2 ^ 32) :
    VerifierEntries.streamFits (WireBridge.ofBytes bs) VerifierEntries.streamLimit = true :=
  VerifierEntries.streamFits_of_len_lt
    (by rw [WireBridge.byteListLen_ofBytes]; omega) (canonicalBytes_ofBytes bs)

/-- Soundness for bounded `DirectEntryOrd` byte-list inputs (`length < 2^32`):
recovers `aggrStreamsFit` and `AggregateStepAccepted` without walking the six child streams. -/
theorem verify_sound_ofBytes {a c : Digest32Words} {env k0 c0 p0 k1 c1 p1 : List UInt8}
    (hk0 : k0.length < 2 ^ 32) (hc0 : c0.length < 2 ^ 32) (hp0 : p0.length < 2 ^ 32)
    (hk1 : k1.length < 2 ^ 32) (hc1 : c1.length < 2 ^ 32) (hp1 : p1.length < 2 ^ 32)
    (accepted : verify a c (WireBridge.ofBytes env) (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
      (WireBridge.ofBytes p0) (WireBridge.ofBytes k1) (WireBridge.ofBytes c1)
      (WireBridge.ofBytes p1) = 1) :
    ∃ w, AggrEnvelope.decode (WireBridge.ofBytes env) = some w ∧ childrenEmpty w = true ∧
      VerifierEntries.aggrStreamsFit (withChildren w (WireBridge.ofBytes k0) (WireBridge.ofBytes c0)
        (WireBridge.ofBytes p0) (WireBridge.ofBytes k1) (WireBridge.ofBytes c1)
        (WireBridge.ofBytes p1)) = true ∧
      AggregateSpec.AggregateStepAccepted a c (withChildren w (WireBridge.ofBytes k0)
        (WireBridge.ofBytes c0) (WireBridge.ofBytes p0) (WireBridge.ofBytes k1)
        (WireBridge.ofBytes c1) (WireBridge.ofBytes p1)) := by
  unfold verify at accepted
  cases h : AggrEnvelope.decodeChecked (WireBridge.ofBytes env) with
  | none => simp [h] at accepted
  | some w =>
    by_cases he : childrenEmpty w = true
    · simp only [h, he, ite_true] at accepted
      have hfit := AggrEnvelope.decodeChecked_fits _ w h
      simp only [VerifierEntries.aggrStreamsFit, Bool.and_eq_true] at hfit
      refine ⟨w, by simp [AggrEnvelope.decode, h, AggrEnvelope.Decoded.toOption], he, ?_,
        AggregateSpec.verifyAggregateStep_sound accepted⟩
      simp only [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
        withChildren, Bool.and_eq_true, hfit.2, and_true]
      simp only [VerifierEntries.streamsFit, Bool.and_eq_true,
        streamFits_ofBytes_lt hk0, streamFits_ofBytes_lt hc0, streamFits_ofBytes_lt hp0,
        streamFits_ofBytes_lt hk1, streamFits_ofBytes_lt hc1, streamFits_ofBytes_lt hp1, and_self]
    · simp [h, he] at accepted

structure Encodable (w : AggrStepWitness) : Prop where
  shape : w.shape < 19
  aux0 : w.auxKind0 < 256
  aux1 : w.auxKind1 < 256
  fits : VerifierEntries.streamFits (AggrEnvelope.encode w) VerifierEntries.streamLimit = true
  fields : ∀ bs ∈ AggrEnvelope.fieldsOf w,
    VerifierEntries.streamFits bs VerifierEntries.streamLimit = true
  pathBound : AggrEnvelope.pathCount w.structuralPaths < 2 ^ 40
  paths : AggrEnvelope.PathEntriesOk .none w.structuralPaths

theorem decodeChecked_encode {w : AggrStepWitness} (h : Encodable w) :
    AggrEnvelope.decodeChecked (AggrEnvelope.encode w) = .some w := by
  have := AggrEnvelope.decode_encode w h.shape h.aux0 h.aux1 h.fits h.fields h.pathBound h.paths
  unfold AggrEnvelope.decode at this
  cases hd : AggrEnvelope.decodeChecked (AggrEnvelope.encode w) <;>
    simp_all [AggrEnvelope.Decoded.toOption]

theorem verify_encode (a c : Digest32Words) (w : AggrStepWitness) (k0 c0 p0 k1 c1 p1 : ByteList)
    (empty : childrenEmpty w = true) (enc : Encodable w)
    (enc' : Encodable (withChildren w k0 c0 p0 k1 c1 p1)) :
    verify a c (AggrEnvelope.encode w) k0 c0 p0 k1 c1 p1 =
      AggrEnvelope.verify a c (AggrEnvelope.encode (withChildren w k0 c0 p0 k1 c1 p1)) := by
  simp only [verify, AggrEnvelope.verify, decodeChecked_encode enc, decodeChecked_encode enc',
    empty, ite_true]
  rfl

end AggrSplit

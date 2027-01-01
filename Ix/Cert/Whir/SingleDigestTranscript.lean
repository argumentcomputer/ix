import Ix.Cert.Whir.SingleDigestHost
import CryptixProofs.CertiWHIR.Exec.TraceExtract.WhirVerExtract

/-! # The joint AIR and WHIR transcript of an accepted bound envelope

The input to WHIR comes from the AIR result computed in the same call.
This includes the hiding mode's weight vector. The caller supplies neither
an opening nor an execution witness. Extraction here is deterministic.
It gives no probability estimate for the resulting adaptive transcripts.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.Whir.BoundVerifier
open private Cryptix.CertiWHIR.Exec.TraceExtract.validateHop4ZkLayout_unpack
  from CryptixProofs.CertiWHIR.Exec.TraceExtract.WhirVerExtract

/-- Use the counts from this schedule, including its terminal round. -/
def countAt (p : WhirParams) (i : Nat) : Nat := p.queries[i]?.getD 0

private theorem counts (p : WhirParams) (i : Nat) (hi : i < p.numRounds) :
    p.queries[i]? = some (countAt p i) := by
  have bound : i < p.queries.length := hi
  simp only [countAt, List.getElem?_eq_getElem bound, Option.getD_some]

theorem rounds (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2) :
    (hop4WhirParamsForHeader hdr).numRounds = 5 := by
  unfold hop4WhirParamsForHeader
  split
  · cases hdr.preset <;> rfl
  · cases hdr.preset <;> cases hdr.zk <;> rfl

/-- Transparent setup and all rounds, including the opening root consumed
by the AIR and the actual claim sent into the first sumcheck. -/
def TransparentRounds (H : Oracle) (p : WhirParams)
    (outer : OuterAirTransparentResult) (body : ByteArray) : Prop :=
  ∃ (c₀ c₁ c₂ : TwoCursor) (t₂ t₃ t₄ : V7Challenger) (initial gamma : GoldilocksExt5)
    (oods : Array (GoldilocksExt5 × GoldilocksExt5)) (mix : GoldilocksExt5),
    TwoCursor.init body = some (.transparent,c₀) ∧
    c₀.readFrontDigest64 = some (c₁,outer.root0) ∧
    sampleChallengeExt5With (whir H)
      ((initWhirChallengerMultiWith (whir H) p outer.zWhir outer.targets).observeDigest64 outer.root0) =
      some (t₂,gamma) ∧
    readOodSamplesWith (whir H) c₁ t₂ p.oodSamples = some (c₂,t₃,oods) ∧
    sampleChallengeExt5With (whir H) t₃ = some (t₄,mix) ∧
    initial.toModel =
      (∑ i : Fin outer.targets.size, outer.targets[i.val].toModel * gamma.toModel ^ i.val) +
        (∑ i : Fin oods.size, mix.toModel ^ (1 + i.val) * oods[i.val].2.toModel) ∧
    Nonempty (WhirCoreExtractGen (whir H) p c₂ t₄ outer.zWhir initial outer.root0
      gamma oods mix none (countAt p))

private theorem trans_rounds {H : Oracle} {p : WhirParams}
    {outer : OuterAirTransparentResult} {body : ByteArray}
    (len : p.numRounds = 5)
    (root : extractWhirRoot0 body = some outer.root0)
    (verified : verifyTransparentMultiWith (whir H) p outer.zWhir outer.targets body = true) :
    TransparentRounds H p outer body := by
  obtain ⟨_,_,_,_,sz,b₀,b₁,b₂,b₃,c₀,c₁,c₂,t₂,t₃,t₄,initial,r,gamma,oods,mix,
    start,read,draw,ood,sample,claimEq,core⟩ := verifyTransparentMultiWith_guards_full verified
  have init := (twoCursor_init_transparent_iff body c₀).mpr ⟨sz,b₀,b₁,b₂,b₃,start⟩
  simp only [extractWhirRoot0, init, bind, Option.bind, read, Option.some.injEq] at root
  subst r
  exact ⟨c₀,c₁,c₂,t₂,t₃,t₄,initial,gamma,oods,mix,init,read,draw,ood,sample,claimEq,
    verifyWhirCoreWith_fullR_extract (by omega) (counts p) core⟩

/-- Bind the actual AIR section, public entries, LogUp layers and WHIR transcript
to one proof body. The proof mode is read from the authenticated header. -/
def JointRun (H : Oracle) (cfg : WhirVerConfig) (p : WhirParams)
    (vk cl h3 : Digest64) (h4a : Option Digest64) (zk : Bool) (body : ByteArray) : Prop :=
  let publicBytes := Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vk cl h3 h4a
  let entries := hop4WhirVerSignedPubEntriesOpt cfg vk cl h3 h4a
  let layers := gkrLayerSchedule (p.logNumRows + 2)
  cfg.isValid = true ∧ p.numRounds = 5 ∧
  if zk then
    let layout := Hop4ZkMaskLayout.build p.logNumRows
    ∃ (air proof : ByteArray) (outer : OuterAirZkResult) (target : GoldilocksExt5)
      (wit : AirSectionZkWitness (whir H) evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p layout publicBytes entries outer)
      (y den : GoldilocksExt5),
      validateHop4ZkLayout p = some layout ∧
      unpackAirEnvelope body .zk = some (air,proof) ∧
      verifyWhirVerAirSectionZkWith (whir H) cfg.phaseTable p layout publicBytes entries air =
        some outer ∧
      y ≠ GoldilocksExt5.one ∧ wit.gkrRecords.size = layers.size ∧
      Nonempty (GkrZkChain 0 0 layers.toList wit.gkrRecords.toList
        #[] y (wit.pubRat.mul den) den wit.rLu wit.yFinal wit.vNum wit.vDen) ∧
      outer.extraMask.msbCoord = wit.zMSh ∧
      (let mask := buildHop4ZkMaskBatch layout wit.pubRat wit.gkrRecords wit.rLu wit.yFinal
         wit.lamNum wit.lamDen wit.offsetAir (wit.zHi.push wit.zM) wit.maskEvalAir
         wit.offsetSh (outer.zWhir.push wit.zMSh) wit.maskEvalSh wit.eta
       outer.extraMask.msbWeights = mask.1 ∧ outer.extraMask.maskEval = mask.2) ∧
      verifyWhirZkWithWeightWith (whir H) p outer.zWhir outer.targetsExt (some outer.extraMask)
        proof = some (outer.root0,target) ∧
      Nonempty (WhirZkWithWeightExtractGen (whir H) p outer.zWhir outer.targetsExt
        outer.extraMask proof outer.root0 target (countAt p.zkExtParams))
  else
    ∃ (air proof : ByteArray) (outer : OuterAirTransparentResult)
      (wit : AirSectionTransWitness (whir H) evalWhirVerBankedAirResidual
        (evalWhirVer16LogupLeaves cfg.phaseTable) p publicBytes entries outer)
      (den : GoldilocksExt5),
      unpackAirEnvelope body .transparent = some (air,proof) ∧
      verifyWhirVerAirSectionTransparentWith (whir H) cfg.phaseTable p publicBytes entries air =
        some outer ∧
      den ≠ GoldilocksExt5.zero ∧
      Nonempty (GkrTransChain 0 layers.toList #[] (wit.pubRat.mul den) den
        wit.rLu wit.vNum wit.vDen) ∧
      extractWhirRoot0 proof = some outer.root0 ∧
      verifyTransparentMultiWith (whir H) p outer.zWhir outer.targets proof = true ∧
      TransparentRounds H p outer proof

private theorem joint {H : Oracle} {cfg : WhirVerConfig} {p : WhirParams}
    {vk cl h3 : Digest64} {h4a : Option Digest64} {zk : Bool} {body : ByteArray}
    (len : p.numRounds = 5)
    (ok : (if zk then
        verifyBoundHop4ZkForWhirVerWith (whir H) cfg p vk cl h3 body h4a
      else verifyBoundHop4TransparentForWhirVerWith (whir H) cfg p vk cl h3 body h4a) = true) :
    JointRun H cfg p vk cl h3 h4a zk body := by
  unfold JointRun
  split at ok
  · rename_i mode
    obtain ⟨valid,layout,air,proof,outer,target,checked,unpacked,ran,verified⟩ :=
      verifyBoundHop4ZkForWhirVerWith_binds_root0_and_whir _ _ _ _ _ _ _ _ ok
    have eq := (Cryptix.CertiWHIR.Exec.TraceExtract.validateHop4ZkLayout_unpack checked).2.2.2
    subst layout
    obtain ⟨wit⟩ := verifyAirSectionZkWithSpec_unpack _ _ _ _ _ _ _ _ _ ran
    obtain ⟨y,den,_,ne,_,size,_,chain⟩ := verifyGkrLogupZkWith_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ wit.hgkr
    have many : 2 ≤ p.zkExtParams.numRounds := by
      change 2 ≤ p.numRounds
      omega
    simp only [mode, ↓reduceIte]
    exact ⟨valid,len,air,proof,outer,target,wit,y,den,checked,unpacked,ran,ne,size,chain,
      wit.hMsbCoord,wit.hMaskBatch,verified,verifyWhirZkWithWeightWith_fullR_extract
        many (counts p.zkExtParams) verified⟩
  · rename_i mode
    obtain ⟨_,_,_,valid,air,proof,outer,unpacked,ran,root,verified⟩ :=
      verifyBoundHop4TransparentForWhirVerWith_binds_root0_and_whir _ _ _ _ _ _ _ _ ok
    obtain ⟨wit⟩ := verifyAirSectionTransparentWithSpec_unpack _ _ _ _ _ _ _ _ ran
    obtain ⟨den,ne,_,chain⟩ := verifyGkrLogupTransparentWith_unpack _ _ _ _ _ _ _ _ _ _ wit.hgkr
    simp only [mode]
    exact ⟨valid,len,air,proof,outer,wit,den,unpacked,ran,ne,chain,root,verified,
      trans_rounds len root verified⟩

/-- The full execution uses only the returned header, proof bytes and one table. -/
def TranscriptAt (H : Oracle) (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (envelope : ByteArray) : Prop :=
  let vk := toP3Digest hdr.innerVkDigest64
  let cl := toP3Digest hdr.claimDigest64
  let h3 := hop3VkDigest64With (whir H) (hop3TierWhirParams hdr.hop3Tier) vk
  let h4a := if hdr.viaM24Bridge then
    some (hop4aVkDigest64With (whir H) (toCryptixHop4Preset hdr.preset) vk h3) else none
  let cfg := WhirVerTables.prodWhirVerConfigFor hdr.viaM24Bridge
    (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
  JointRun H cfg (hop4WhirParamsForHeader hdr) vk cl h3 h4a hdr.zk
    (envelope.extract whirHeaderV2Len envelope.size)

theorem accepted_transcript {H : Oracle} {key wire envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2} (ok : verify H key wire envelope = .ok hdr) :
    TranscriptAt H hdr envelope :=
  joint (H := H) (zk := hdr.zk) (len := rounds hdr) (ok := (accepted ok).2.2.2.2.2)

theorem installed_transcript {key wire envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (ok : verifyBoundWhirEnvelopeV2Bytes key wire envelope = .ok hdr) :
    TranscriptAt concrete hdr envelope := by
  rw [← verify_concrete] at ok
  exact accepted_transcript ok

/-- The fixed bus and direct aggregate consume the same authenticated header
and schedule. The verifier computes the evaluation point and targets internally. -/
theorem aggregate_transcript {H : Oracle} {fixed : Bool}
    {pin vmKey selfKey statement env : ByteArray} {vmIdx idx : Nat}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (ok : verifyAggregate H fixed pin vmKey vmIdx selfKey idx statement env = .ok hdr) :
    TranscriptAt H hdr env := by
  obtain ⟨_,_,_,_,called,_,_⟩ := accepted_aggregate ok
  exact accepted_transcript called

/-- info: 'Ix.Cert.Whir.SingleDigest.aggregate_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_transcript

/-- info: 'Ix.Cert.Whir.SingleDigest.rounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms rounds

/-- info: 'Ix.Cert.Whir.SingleDigest.accepted_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_transcript

/-- info: 'Ix.Cert.Whir.SingleDigest.installed_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_transcript

end Ix.Cert.Whir.SingleDigest

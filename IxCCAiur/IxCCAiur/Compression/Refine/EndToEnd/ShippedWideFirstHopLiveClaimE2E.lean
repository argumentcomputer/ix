import IxCCAiur.Compression.Refine.EndToEnd.ShippedWideFirstHopE2E

/-!
# The live claim chain of a ladder with a wide first hop (`Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E`)

`ShippedCompressWrapMultiHopE2E` lifts the per-hop mirror statements of a tiling2 ladder to the
live claim chain: `ShippedLiveOuterClaimHolds` (what the checked claim validators and the pin
chain say of the hop proofs) gives `ShippedLiveOuterClaimUnchained` (the pin chain evaluates, and
every hop's target `(vkDig i, cb i)` has an accepting proof, up to a second preimage of the
statement digest). Both predicates ask a tiling2 claim witness of every hop, so they have no
instance on the shipped ladder, whose first hop is wide (`WideFirstHopMultiHopE2E`). This file is
the same lifting for a ladder whose first hop is the shipped wide hop.

* `batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned`: a pinned acceptance on claim
  bytes that pass `OuterCompact.outerClaimOkWideCompressWrapWithEntry idx` has, as the one claim
  of its preamble, the 18 words `1`, `idx`, eight zeros and the words of the statement digest.
  This is the wide counterpart of
  `batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned`.
* `ShippedWideHopOuterClaimWitness`: the claim witness of the wide hop (the two hypotheses of
  that lemma), the counterpart of `ShippedHopOuterClaimWitness.pinned`.
* `LadderClaimHolds`, `ladderMirror_chain_of_hopPins`: the deterministic chain theorem
  `compressWrapMultiHopMirror_chain_of_hopPins` over any `Fin (m + 1) → LadderHop`.
* `ShippedWideLiveOuterClaimHolds`, `ShippedWideLiveOuterClaimUnchained`,
  `shipped_wide_outerClaim_multihop_chain_sound`: the live predicates and their soundness for the
  ladder `wideFirstLadder h0.toWidePinnedHop tail`.
* `LadderLivePcdConclusion`, `ladder_live_of_threeStage_heterogeneous_conclusion`: any
  deterministic consequence of the mirror statements moved inside the event of
  `LadderHeterogeneousPcdConclusion` (`prob_mono`; the experiment, the assumption and the three
  bounds are unchanged).
* `shipped_wide_threeStage_multihop_liveOuterClaim_pcd_compose` and its four-hop instance: the
  three-stage conclusion on the shipped ladder shape with the live event.

The pin chain needs no new fact: `outerHopPinClaimsBytes` already has the wide branch
(`tiling2Spec? = none`), and `outerHopPinClaimsBytes_wide` states what it computes there.

What this file does not do. As in `ShippedLiveOuterClaimHolds`, the live predicate is a condition
on the outcome inside the event, and its claim witnesses (`hacc`, `hclaim`) are conjuncts of it,
not facts derived from the hop specifications. The hypotheses of the hop packages are unchanged
(see `ShippedWideFirstHopE2E`). The four-stage and frontend liftings are not restated.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.VerifyBytesCompactSingle
open CertiFri.P3.VerifyBytesZkKeyed CertiFri.P3.VerifyBytesZkSingleSound
open CertiFri.P3.VerifyBytesZkSingleKeyed CertiFri.P3.CompactZkTransfer
open CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8 address_blake3Pure_size certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields8B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.ShippedWideFirstHopE2E

/-! ## The claim of a wide statement-root hop -/

private theorem foldl_append_claims_toList
    (hs : List (ShardHeader Goldilocks Digest)) (init : Array (Array Goldilocks)) :
    (hs.foldl (fun acc h => acc ++ h.claims) init).toList =
      init.toList ++ hs.flatMap (fun h => h.claims.toList) := by
  induction hs generalizing init with
  | nil => simp
  | cons h tl ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, Array.toList_append, List.append_assoc]

private theorem list_eq_two_cons_drop {α : Type} (l : List α) (h1 : 1 < l.length) :
    l = l[0]'(Nat.lt_trans Nat.zero_lt_one h1) :: l[1]'h1 :: l.drop 2 := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h1
  · simp at h1
  · rfl

/-- An 18-word claim row whose first two words are `1` and `idx` and whose other sixteen are
`args`, as a row of field elements. -/
private theorem wideClaimRow_toZMod {c : Array Goldilocks} {d0 d1 : Goldilocks} {idx : ℕ}
    {args : List ℕ}
    (hsz : c.size = 18)
    (h0 : (c.getD 0 d0).val.toNat = 1)
    (h1 : (c.getD 1 d1).val.toNat = idx)
    (hargs : ((c.extract 2 18).toList.map fun x => x.val.toNat) = args) :
    c.toList.map Goldilocks.toZMod =
      (1 : Fp) :: (idx : Fp) :: args.map (fun w : Nat => (w : Fp)) := by
  have hp0 : 0 < c.size := by omega
  have hp1 : 1 < c.size := by omega
  have hl1 : 1 < c.toList.length := by simpa using hp1
  have hg0 : c.getD 0 d0 = c.toList[0]'(Nat.lt_trans Nat.zero_lt_one hl1) := by
    simp [Array.getD, hp0]
  have hg1 : c.getD 1 d1 = c.toList[1]'hl1 := by
    simp [Array.getD, hp1]
  have hext : (c.extract 2 18).toList = c.toList.drop 2 := by
    rw [Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by simp [hsz])
  have hc : c.toList = c.getD 0 d0 :: c.getD 1 d1 :: (c.extract 2 18).toList := by
    rw [hg0, hg1, hext]
    exact list_eq_two_cons_drop c.toList hl1
  have hz0 : Goldilocks.toZMod (c.getD 0 d0) = (1 : Fp) := by
    show (((c.getD 0 d0).val.toNat : ℕ) : Fp) = 1
    rw [h0]
    exact Nat.cast_one
  have hz1 : Goldilocks.toZMod (c.getD 1 d1) = (idx : Fp) := by
    show (((c.getD 1 d1).val.toNat : ℕ) : Fp) = (idx : Fp)
    rw [h1]
  have hzt : (c.extract 2 18).toList.map Goldilocks.toZMod =
      args.map (fun w : Nat => (w : Fp)) := by
    rw [← hargs, List.map_map]
    rfl
  rw [hc, List.map_cons, List.map_cons, hz0, hz1, hzt]
  rfl

/-- **The claim of a wide statement-root hop, from its pinned acceptance.** If the pinned
multi-arity byte verifier accepts `proofBytes` on `claimsBytes`, and `claimsBytes` passes the wide
statement-root claim check `outerClaimOkWideCompressWrapWithEntry idx` for the inner key digest
`innerVk` and the digest of the inner claims `innerCb`, then the preamble of the proof has one
claim: `1`, `idx`, eight zeros, and the words of
`compressWrapStmtDigest innerVk innerCb`. This is the hypothesis of
`OuterWideCompressWrapMirrorLenientHolds idx` at `zeroDigest8` and that digest. -/
theorem batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {vkBytes : ByteArray} {idx : ℕ}
    {claimsBytes proofBytes innerVk innerCb : ByteArray}
    (hacc : P.verifyBytesPinnedOf G vkBytes claimsBytes
      (CertiFri.P3.Wire.encodeMessages #[]) proofBytes = true)
    (hclaim : outerClaimOkWideCompressWrapWithEntry idx claimsBytes innerVk
      (CertiFri.P3.blake3 innerCb) = true) :
    innerVk.size = 32 ∧
    batchClaimsFp (pinnedBatchOf proofBytes).batch.preamble =
      [(1 : Fp) :: (idx : Fp) ::
        (List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest innerVk innerCb))] := by
  obtain ⟨hvk, -, c, hdec, hsz, h0, h1, hargs⟩ :=
    outerClaimOkWideCompressWrapWithEntry_spec hclaim
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hdecC', -, hdecP, -, -, hclEq, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hdecC'
  cases hdecC'
  have hpb : pinnedBatchOf proofBytes = pb := by
    simp [pinnedBatchOf, hdecP]
  have hclaimsEq : ∀ cl : Array (Array Goldilocks), batchClaims pb.batch = cl →
      batchClaimsFp pb.batch.preamble =
        cl.toList.map fun r => r.toList.map Goldilocks.toZMod := by
    intro cl hcl
    rw [← hcl]
    unfold batchClaimsFp batchClaims
    rw [← Array.foldl_toList, foldl_append_claims_toList]
    simp only [List.nil_append, List.map_flatMap]
    rfl
  have hrow := wideClaimRow_toZMod hsz h0 h1 hargs
  rw [compressWrapStatementArgs_map_fp] at hrow
  refine ⟨hvk, ?_⟩
  rw [hpb, hclaimsEq _ hclEq]
  show [c.toList.map Goldilocks.toZMod] = _
  rw [hrow]
  rfl

/-- **The claim witness of the wide hop** on a proof `cp = (claims bytes, proof bytes)`, for the
target `(targetVk, targetCb)`: some pinned multi-arity acceptance of `cp`, and the wide
statement-root claim check on its claim bytes. The counterpart of
`ShippedHopOuterClaimWitness.pinned` for a hop with no tiling2 claim shape. -/
inductive ShippedWideHopOuterClaimWitness (idx : ℕ) (cp : ByteArray × ByteArray)
    (targetVk targetCb : ByteArray) : Prop where
  | pinned
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {vkBytes : ByteArray}
      (hacc : P.verifyBytesPinnedOf G vkBytes cp.1
        (CertiFri.P3.Wire.encodeMessages #[]) cp.2 = true)
      (hclaim : outerClaimOkWideCompressWrapWithEntry idx cp.1
        targetVk (CertiFri.P3.blake3 targetCb) = true)

theorem ShippedWideHopOuterClaimWitness.batchClaimsFp_eq
    {idx : ℕ} {cp : ByteArray × ByteArray} {targetVk targetCb : ByteArray}
    (w : ShippedWideHopOuterClaimWitness idx cp targetVk targetCb) :
    batchClaimsFp (pinnedBatchOf cp.2).batch.preamble =
      [(1 : Fp) :: (idx : Fp) ::
        (List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest targetVk targetCb))] := by
  cases w with
  | pinned hacc hclaim =>
    exact (batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned hacc hclaim).2

theorem ShippedWideHopOuterClaimWitness.targetVk_size
    {idx : ℕ} {cp : ByteArray × ByteArray} {targetVk targetCb : ByteArray}
    (w : ShippedWideHopOuterClaimWitness idx cp targetVk targetCb) :
    targetVk.size = 32 := by
  cases w with
  | pinned hacc hclaim =>
    exact (batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned hacc hclaim).1

/-- **The step of the pin chain at a wide pin** (`tiling2Spec? = none`, canonical header words):
the claim bytes it reconstructs are the single 18-word claim of the entry header and the
statement arguments. -/
theorem outerHopPinClaimsBytes_wide {pin : OuterHopPin} (hspec : pin.tiling2Spec? = none)
    (hch : pin.entryCallChannel < Goldilocks.order) (hfn : pin.entryFnIndex < Goldilocks.order)
    (curVk curClaimsDig : ByteArray) :
    outerHopPinClaimsBytes pin curVk curClaimsDig =
      some (serializeSingleClaimWords ([pin.entryCallChannel, pin.entryFnIndex] ++
        compressWrapStatementArgs curVk curClaimsDig)) := by
  have hb : (decide (Goldilocks.order ≤ pin.entryCallChannel) ||
      decide (Goldilocks.order ≤ pin.entryFnIndex)) = false := by
    have e1 : decide (Goldilocks.order ≤ pin.entryCallChannel) = false :=
      decide_eq_false (Nat.not_le.mpr hch)
    have e2 : decide (Goldilocks.order ≤ pin.entryFnIndex) = false :=
      decide_eq_false (Nat.not_le.mpr hfn)
    rw [e1, e2]
    rfl
  unfold outerHopPinClaimsBytes
  dsimp only
  simp only [hspec, hb, Bool.false_eq_true, ↓reduceIte]

/-! ## The deterministic chain theorem over a ladder -/

/-- **The claim of a ladder hop on a preamble, for the target `(vkDig, cb)`**: what the hop's
mirror statement `LadderHop.Stmt` is applied to. For a wide hop, the one 18-word claim; for a
narrow hop, a tiling2 root specification of the hop's entry with the two digest arguments whose
request rows are the claims. -/
def LadderClaimHolds : LadderHop → BatchPreamble Goldilocks Digest → ByteArray → ByteArray → Prop
  | .wide h, pre, vkDig, cb =>
      batchClaimsFp pre =
        [(1 : Fp) :: (h.idx : Fp) ::
          (List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest vkDig cb))]
  | .narrow h, pre, vkDig, cb =>
      ∃ R : Tiling2RootSpec h.base,
        R.name = h.extName ∧
        R.args =
          [IxVM.Refinement.digestValue zeroDigest8,
           IxVM.Refinement.digestValue (compressWrapStmtDigest vkDig cb)] ∧
        batchClaimsFp pre = requestClaimRows h.base.S h.base.idOf R.root

theorem ladderClaimHolds_wide {h : CompressWrapWidePinnedHop}
    {pre : BatchPreamble Goldilocks Digest} {vkDig cb : ByteArray}
    (hc : batchClaimsFp pre =
      [(1 : Fp) :: (h.idx : Fp) ::
        (List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest vkDig cb))]) :
    LadderClaimHolds (.wide h) pre vkDig cb := hc

theorem ladderClaimHolds_narrow {h : CompressWrapNarrowHop}
    {pre : BatchPreamble Goldilocks Digest} {vkDig cb : ByteArray}
    (R : Tiling2RootSpec h.base) (hn : R.name = h.extName)
    (ha : R.args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest vkDig cb)])
    (hc : batchClaimsFp pre = requestClaimRows h.base.S h.base.idOf R.root) :
    LadderClaimHolds (.narrow h) pre vkDig cb := by
  show ∃ R : Tiling2RootSpec h.base,
    R.name = h.extName ∧
    R.args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest vkDig cb)] ∧
    batchClaimsFp pre = requestClaimRows h.base.S h.base.idOf R.root
  exact ⟨R, hn, ha, hc⟩

/-- A hop's mirror statement on a preamble with the hop's claim for `(vkDig, cb)` gives the
mirror of the statement root at that target. -/
theorem ladderMirror_of_claimHolds (h : LadderHop) {pre : BatchPreamble Goldilocks Digest}
    {vkDig cb : ByteArray} (hS : h.Stmt pre) (hC : LadderClaimHolds h pre vkDig cb) :
    CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest vkDig cb) := by
  cases h with
  | wide h =>
    have hS' : OuterWideCompressWrapMirrorLenientHolds h.idx pre := hS
    have hC' : batchClaimsFp pre =
        [(1 : Fp) :: (h.idx : Fp) ::
          (List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest vkDig cb))] := hC
    exact hS' zeroDigest8 _ hC'
  | narrow h =>
    have hS' : OuterTiling2CompressWrapMirrorLenientHolds h.extName h.base pre := hS
    have hC' : ∃ R : Tiling2RootSpec h.base,
        R.name = h.extName ∧
        R.args =
          [IxVM.Refinement.digestValue zeroDigest8,
           IxVM.Refinement.digestValue (compressWrapStmtDigest vkDig cb)] ∧
        batchClaimsFp pre = requestClaimRows h.base.S h.base.idOf R.root := hC
    obtain ⟨R, hn, ha, hc⟩ := hC'
    exact hS' zeroDigest8 _ R hn ha hc

/-- **The lenient mirror chain over a ladder** (`compressWrapMultiHopMirror_chain_lenient` with
`LadderHop`): from the mirror statements of every hop and every hop's claim for its target,
either every target `(vkDig i, cb i)` has a key and a proof that the recursive verifier accepts,
or some target has a second preimage of its statement digest. -/
theorem ladderMirror_chain_lenient {k : ℕ} {hops : Fin k → LadderHop}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : LadderMirrorHolds hops pres)
    (vkDig cb : Fin k → ByteArray)
    (hvkSize : ∀ i : Fin k, (vkDig i).size = 32)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (hclaims : ∀ i : Fin k, LadderClaimHolds (hops i) (pres i) (vkDig i) (cb i)) :
    (∀ i : Fin k,
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        (_root_.Address.blake3Pure kb).hash = vkDig i ∧
        digest8OfWords sd = packDigest8 ⟨vkDig i⟩ ∧
        digest8OfWords cd = packDigest8 (_root_.Address.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
  by_cases hCol :
      ∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases compressWrapMirror_knownTarget (hvkSize i) (hcbSize i)
      (ladderMirror_of_claimHolds (hops i) (hChain i) (hclaims i)) with hAcc | hC
    · exact hAcc
    · exact absurd ⟨i, hC⟩ hCol

/-- **The chain theorem over a ladder** (`compressWrapMultiHopMirror_chain_of_hopPins` with
`LadderHop`): the pin chain evaluates to the last target, the expected arguments of the outermost
claim are those of the last target, and the conclusion of `ladderMirror_chain_lenient`. -/
theorem ladderMirror_chain_of_hopPins {m : ℕ} {hops : Fin (m + 1) → LadderHop}
    {pres : Fin (m + 1) → BatchPreamble Goldilocks Digest}
    (hChain : LadderMirrorHolds hops pres)
    (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (hvk0 : (vkDig 0).size = 32)
    (hpinSizes : ∀ i : Fin m, (pins i).vkDigest.size = 32)
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    (hcbSize : ∀ i : Fin (m + 1), (cb i).size < 2 ^ 35)
    (hclaims : ∀ i : Fin (m + 1), LadderClaimHolds (hops i) (pres i) (vkDig i) (cb i)) :
    chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (CertiFri.P3.blake3 (cb 0)) =
      some (vkDig (Fin.last m), CertiFri.P3.blake3 (cb (Fin.last m))) ∧
    tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (CertiFri.P3.blake3 (cb 0)) =
      some (compressWrapStatementArgs (vkDig (Fin.last m))
        (CertiFri.P3.blake3 (cb (Fin.last m)))) ∧
    ((∀ i : Fin (m + 1),
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        (_root_.Address.blake3Pure kb).hash = vkDig i ∧
        digest8OfWords sd = packDigest8 ⟨vkDig i⟩ ∧
        digest8OfWords cd = packDigest8 (_root_.Address.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i))) := by
  have hvkAll : ∀ i : Fin (m + 1), (vkDig i).size = 32 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hvk0
    · rw [hvkStep j]; exact hpinSizes j
  exact ⟨chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep,
    tiling2ExpectedArgs_ofFn_eq pins vkDig cb hvk0 hpinSizes hvkStep hcbStep,
    ladderMirror_chain_lenient hChain vkDig cb hvkAll hcbSize hclaims⟩

/-! ## The live predicates of a ladder with the shipped wide first hop -/

theorem wideFirstLadder_zero {m : ℕ} (h0 : CompressWrapWidePinnedHop)
    (tail : Fin (m + 1) → ShippedMultiHop) : wideFirstLadder h0 tail 0 = .wide h0 :=
  Fin.cons_zero _ _

theorem wideFirstLadder_succ {m : ℕ} (h0 : CompressWrapWidePinnedHop)
    (tail : Fin (m + 1) → ShippedMultiHop) (i : Fin (m + 1)) :
    wideFirstLadder h0 tail i.succ = .narrow (tail i).toCompressWrapNarrowHop :=
  Fin.cons_succ _ _ i

/-- **The live claim facts of a ladder with the shipped wide first hop and `m + 1` shipped
hops**, the counterpart of `ShippedLiveOuterClaimHolds`. Hop `0` is the wide hop `h0`, hop
`i.succ` is `tail i`; hop `i` proves the statement root of the target `(vkDig i, cb i)`.

* the tail is pinned except for its last hop;
* each hop's key hashes to the key digest of the next target (`h0.vkBytes` to `vkDig 1`);
* the pins chain the targets (`outerHopPinClaimsBytes`), with 32-byte digests and bounded claims;
* the wide hop's proof has a `ShippedWideHopOuterClaimWitness` for `(vkDig 0, cb 0)`;
* each tail hop's proof has a `ShippedHopOuterClaimWitness` for its target, on a root
  specification `R i` of its entry with the two digest arguments.

`(vkDig 0).size = 32` is not asked: the wide claim check gives it. -/
def ShippedWideLiveOuterClaimHolds {m : ℕ}
    (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1 + 1) → ByteArray × ByteArray)
    (pins : Fin (m + 1) → OuterHopPin)
    (vkDig cb : Fin (m + 1 + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (tail i).toCompressWrapNarrowHop.base) : Prop :=
  (∀ i : Fin m, (tail i.castSucc).isPinned = true) ∧
  (tail (Fin.last m)).isPinned = false ∧
  (_root_.Address.blake3Pure h0.vkBytes).hash = vkDig 1 ∧
  (∀ i : Fin m, (_root_.Address.blake3Pure (tail i.castSucc).vkBytes).hash = vkDig i.succ.succ) ∧
  (∀ i : Fin (m + 1), (pins i).vkDigest.size = 32) ∧
  (∀ i : Fin (m + 1), vkDig i.succ = (pins i).vkDigest) ∧
  (∀ i : Fin (m + 1),
    outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) =
      some (cb i.succ)) ∧
  (∀ i : Fin (m + 1 + 1), (cb i).size < 2 ^ 35) ∧
  (∀ i : Fin (m + 1), (R i).name = (tail i).toCompressWrapNarrowHop.extName) ∧
  (∀ i : Fin (m + 1), (R i).args =
    [IxVM.Refinement.digestValue zeroDigest8,
     IxVM.Refinement.digestValue (compressWrapStmtDigest (vkDig i.succ) (cb i.succ))]) ∧
  ShippedWideHopOuterClaimWitness h0.idx (cps 0) (vkDig 0) (cb 0) ∧
  (∀ i : Fin (m + 1),
    ShippedHopOuterClaimWitness (tail i) (cps i.succ) (R i) (vkDig i.succ) (cb i.succ))

/-- **The unchained conclusion on a ladder with the shipped wide first hop**, the counterpart of
`ShippedLiveOuterClaimUnchained`: the pinning discipline and the key-hash chain of the live
predicate, the pin chain as `HopChainValid`, `chainHopStatementsChecked` and
`tiling2ExpectedArgs true`, and for every target `(vkDig i, cb i)` (target `0` is the one the
wide hop proves) a key of that digest and a proof the recursive verifier accepts on `cb i`, or a
second preimage of some target's statement digest. -/
def ShippedWideLiveOuterClaimUnchained {m : ℕ}
    (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    (pins : Fin (m + 1) → OuterHopPin)
    (vkDig cb : Fin (m + 1 + 1) → ByteArray) : Prop :=
  (∀ i : Fin m, (tail i.castSucc).isPinned = true) ∧
  (tail (Fin.last m)).isPinned = false ∧
  (_root_.Address.blake3Pure h0.vkBytes).hash = vkDig 1 ∧
  (∀ i : Fin m, (_root_.Address.blake3Pure (tail i.castSucc).vkBytes).hash = vkDig i.succ.succ) ∧
  HopChainValid (List.ofFn pins) (vkDig 0) (CertiFri.P3.blake3 (cb 0))
    (vkDig (Fin.last (m + 1))) (CertiFri.P3.blake3 (cb (Fin.last (m + 1)))) ∧
  chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (CertiFri.P3.blake3 (cb 0)) =
    some (vkDig (Fin.last (m + 1)), CertiFri.P3.blake3 (cb (Fin.last (m + 1)))) ∧
  tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (CertiFri.P3.blake3 (cb 0)) =
    some (compressWrapStatementArgs (vkDig (Fin.last (m + 1)))
      (CertiFri.P3.blake3 (cb (Fin.last (m + 1))))) ∧
  ((∀ i : Fin (m + 1 + 1),
    ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      (_root_.Address.blake3Pure kb).hash = vkDig i ∧
      digest8OfWords sd = packDigest8 ⟨vkDig i⟩ ∧
      digest8OfWords cd = packDigest8 (_root_.Address.blake3Pure (cb i)) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
  (∃ i : Fin (m + 1 + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)))

/-- **Live claim chain soundness on a ladder with the shipped wide first hop**: the mirror
statements of every hop and the live claim facts give the unchained conclusion. The counterpart
of `shipped_outerClaimOkTiling2Checked_multihop_chain_sound`. -/
theorem shipped_wide_outerClaim_multihop_chain_sound {m : ℕ}
    (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1 + 1) → ByteArray × ByteArray)
    (hChain : LadderMirrorHolds (wideFirstLadder h0.toWidePinnedHop tail)
      (fun i => (wideFirstLadder h0.toWidePinnedHop tail i).preambleOf (cps i)))
    (pins : Fin (m + 1) → OuterHopPin)
    (vkDig cb : Fin (m + 1 + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (tail i).toCompressWrapNarrowHop.base)
    (hLive : ShippedWideLiveOuterClaimHolds h0 tail cps pins vkDig cb R) :
    ShippedWideLiveOuterClaimUnchained h0 tail pins vkDig cb := by
  obtain ⟨hPinPre, hLastUnp, hVk0, hVkBind, hpinSizes, hvkStep, hcbStep, hcbSize,
    hRname, hRargs, hwit0, hwit⟩ := hLive
  have hclaims : ∀ i : Fin (m + 1 + 1),
      LadderClaimHolds (wideFirstLadder h0.toWidePinnedHop tail i)
        ((wideFirstLadder h0.toWidePinnedHop tail i).preambleOf (cps i)) (vkDig i) (cb i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [wideFirstLadder_zero]
      exact ladderClaimHolds_wide (h := h0.toWidePinnedHop) hwit0.batchClaimsFp_eq
    · rw [wideFirstLadder_succ]
      exact ladderClaimHolds_narrow (R j) (hRname j) (hRargs j)
        (hwit j).batchClaimsFp_eq_requestClaimRows
  obtain ⟨hchk, hexp, hlen⟩ := ladderMirror_chain_of_hopPins hChain pins vkDig cb
    hwit0.targetVk_size hpinSizes hvkStep hcbStep hcbSize hclaims
  exact ⟨hPinPre, hLastUnp, hVk0, hVkBind,
    (chainHopStatementsChecked_eq_some_iff _ _ _ _ _).mp hchk, hchk, hexp, hlen⟩

/-- **The innermost statement root from the wide hop's claim witness**: the mirror statements of
the ladder and the wide hop's witness for `(innerVk, innerClaims)` give the mirror of the
statement root of the inner proof. The counterpart of
`shipped_outerClaimOkTiling2Checked_multihop_innerRoot`. -/
theorem shipped_wide_outerClaim_multihop_innerRoot {m : ℕ}
    (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1 + 1) → ByteArray × ByteArray)
    (hChain : LadderMirrorHolds (wideFirstLadder h0.toWidePinnedHop tail)
      (fun i => (wideFirstLadder h0.toWidePinnedHop tail i).preambleOf (cps i)))
    {innerVk innerClaims : ByteArray}
    (hwit₀ : ShippedWideHopOuterClaimWitness h0.idx (cps 0) innerVk innerClaims) :
    CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest innerVk innerClaims) := by
  have h := hChain 0
  rw [wideFirstLadder_zero] at h
  exact ladderMirror_of_claimHolds (.wide h0.toWidePinnedHop) h
    (ladderClaimHolds_wide (h := h0.toWidePinnedHop) hwit₀.batchClaimsFp_eq)

/-! ## The live event inside the three-stage conclusion -/

/-- **The heterogeneous three-stage conclusion over a ladder, with a live event**:
`LadderHeterogeneousPcdConclusion` with the mirror failure `¬ LadderMirrorHolds …` of its event
replaced by `Live … ∧ ¬ Unchained …`, for predicates `Live` and `Unchained` on the hop proofs
and on per-outcome pins, targets and root specifications (`RS` is the type of the latter). The
experiment, the assumption and the three bounds are those of
`LadderHeterogeneousPcdConclusion`. -/
def LadderLivePcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (RS : Type)
    (Live : (Fin (m + 1) → ByteArray × ByteArray) → (Fin m → OuterHopPin) →
      (Fin (m + 1) → ByteArray) → (Fin (m + 1) → ByteArray) → RS → Prop)
    (Unchained : (Fin m → OuterHopPin) → (Fin (m + 1) → ByteArray) →
      (Fin (m + 1) → ByteArray) → Prop) :
    Prop :=
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp => (hops i).Stmt ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost outerHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ (pins : (Digest × Digest) × A → Fin m → OuterHopPin)
          (vkDig cb : (Digest × Digest) × A → Fin (m + 1) → ByteArray)
          (rootSpec : (Digest × Digest) × A → RS)
          (d : ℕ),
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              let x := (out.1.1, out.1.2.1.2)
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
              out.2 = true ∧
              Live (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
              (¬ Unchained (pins x) (vkDig x) (cb x) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **A deterministic consequence of the mirror statements, inside the event**: if on every
outcome the mirror statements of the ladder and `Live` give `Unchained`, the conclusion of
`LadderHeterogeneousPcdConclusion` holds with the event `Live ∧ (¬ Unchained ∨ InnerFails)`, in
the same experiment and with the same bounds (`prob_mono`). The ladder counterpart of
`shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion`. -/
theorem ladder_live_of_threeStage_heterogeneous_conclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {RS : Type}
    {Live : (Fin (m + 1) → ByteArray × ByteArray) → (Fin m → OuterHopPin) →
      (Fin (m + 1) → ByteArray) → (Fin (m + 1) → ByteArray) → RS → Prop}
    {Unchained : (Fin m → OuterHopPin) → (Fin (m + 1) → ByteArray) →
      (Fin (m + 1) → ByteArray) → Prop}
    (hSound : ∀ (cps : Fin (m + 1) → ByteArray × ByteArray) (pins : Fin m → OuterHopPin)
      (vkDig cb : Fin (m + 1) → ByteArray) (rs : RS),
      LadderMirrorHolds hops (fun i => (hops i).preambleOf (cps i)) →
      Live cps pins vkDig cb rs → Unchained pins vkDig cb)
    (hConc : LadderHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails) :
    LadderLivePcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      RS Live Unchained := by
  obtain ⟨specs, vA, hvA, vV, hvV, hSpecs, hBody⟩ := hConc
  unfold LadderLivePcdConclusion
  refine ⟨specs, vA, hvA, vV, hvV, hSpecs,
    fun preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
        hopOut rootI hClass WI hWI pins vkDig cb rootSpec d => ?_⟩
  obtain ⟨Valid, ch, hValid, hChGood, hChVm, hp1, hp2, hp3⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
      hopOut rootI hClass WI hWI d
  have hMono :
      prob (fun out l =>
          let x := (out.1.1, out.1.2.1.2)
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
          out.2 = true ∧
          Live (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
          (¬ Unchained (pins x) (vkDig x) (cb x) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ LadderMirrorHolds hops
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] :=
    prob_mono
      (fun out l ⟨hAcc, hOkI, hLive, hBad⟩ =>
        ⟨hAcc, hOkI, hBad.imp_left fun hNotUnchained hMir =>
          hNotUnchained
            (hSound (fun i => hopOut i (out.1.1, out.1.2.1.2)) _ _ _ _ hMir hLive)⟩)
      _ _
  exact ⟨Valid, ch, hValid, hChGood, hChVm, hMono.trans hp1, hMono.trans hp2, hMono.trans hp3⟩

/-- **The three-stage conclusion with the live event, on a ladder with the shipped wide first
hop and `m + 1` shipped hops.** In the joint experiment of
`shipped_wide_threeStage_multihop_heterogeneous_pcd_compose` (same adversary, same
`ChildKnowledgeAfter` assumption, same three bounds), the event "every hop's proof is accepted,
the inner verifier accepts, `ShippedWideLiveOuterClaimHolds` holds of the hop proofs, and
`ShippedWideLiveOuterClaimUnchained` fails or the inner statement fails" has the stated
probability bound. -/
theorem shipped_wide_threeStage_multihop_liveOuterClaim_pcd_compose
    {m : ℕ} (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderLivePcdConclusion (wideFirstLadder h0.toWidePinnedHop tail) kA TA sysA kV TV sysV idxV
      rowCap AggrRel InnerFails
      ((i : Fin (m + 1)) → Tiling2RootSpec (tail i).toCompressWrapNarrowHop.base)
      (ShippedWideLiveOuterClaimHolds h0 tail)
      (ShippedWideLiveOuterClaimUnchained h0 tail) :=
  ladder_live_of_threeStage_heterogeneous_conclusion (wideFirstLadder h0.toWidePinnedHop tail)
    (fun cps pins vkDig cb R hMir hLive =>
      shipped_wide_outerClaim_multihop_chain_sound h0 tail cps hMir pins vkDig cb R hLive)
    (shipped_wide_threeStage_multihop_heterogeneous_pcd_compose h0 tail hInner)

/-- **The three-stage conclusion with the live event on the shipped four-hop ladder** (wide,
tiling2, tiling2, outer). -/
theorem shipped_wide_threeStage_4hop_liveOuterClaim_pcd_compose
    (h1 : ShippedWidePinnedHop) (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderLivePcdConclusion (shippedFourHopLadder h1.toWidePinnedHop h2 h3 h4) kA TA sysA kV TV
      sysV idxV rowCap AggrRel InnerFails
      ((i : Fin 3) → Tiling2RootSpec
        ((![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] :
          Fin 3 → ShippedMultiHop) i).toCompressWrapNarrowHop.base)
      (ShippedWideLiveOuterClaimHolds h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4])
      (ShippedWideLiveOuterClaimUnchained h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4]) :=
  shipped_wide_threeStage_multihop_liveOuterClaim_pcd_compose (m := 2) h1
    ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] hInner

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E.batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_of_outerClaimOkWideCompressWrapWithEntry_pinned

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E.shipped_wide_outerClaim_multihop_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_wide_outerClaim_multihop_chain_sound

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E.shipped_wide_outerClaim_multihop_innerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_wide_outerClaim_multihop_innerRoot

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E.shipped_wide_threeStage_4hop_liveOuterClaim_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_wide_threeStage_4hop_liveOuterClaim_pcd_compose

end Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E

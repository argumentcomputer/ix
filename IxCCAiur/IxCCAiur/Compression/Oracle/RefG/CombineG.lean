import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.RefG.TranscriptG
import IxCCAiur.Compression.Oracle.RefG.MmcsG
import IxCCAiur.Compression.Oracle.RefG.PcsSmallG
import IxCCAiur.Compression.Oracle.RefG.PcsFriG
import IxCCAiur.Compression.Oracle.RefG.StarkVerifierG
import IxCCAiur.Compression.Oracle.RefG.AggrSliceG
import IxCCAiur.Compression.Refine.Rep.Abs
import IxCCAiur.Compression.Refine.Aggr.ShapesHash
import IxCCAiur.Compression.Refine.Aggr.FixedClaims

/-! # Callback-Free Oracle-Parametric Refinement Assembly (`RefineG.Combine`)

Snaps the six oracle-parametric refinement modules (`TranscriptG`, `MmcsG`, `PcsSmallG`, `PcsFriG`,
`StarkVerifierG`, `AggrSliceG`) into a callback-free stack for the Protocol `v6` STARK verifier and
`MultiStark::ix_aggr` against an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`,
parameterized only by `Refine.FieldArgsBounded cs Refine.callBound`,
`RefineG.Transcript.SampleBoundG G fuel cs`, and (for the weak-verifier corollaries)
`RefineG.AggrSlice.ChildWeakBridgeG G`.

## Contents

1. **Sampler-bound bridge and callee records:** `pcsSmallSampleBoundG_of_transcript`,
   `sampleBoundG_tracePredMono`, `smallCalleesG`, `pcsFriCalleesG`, and `svCalleesG`.
2. **Closed PCS, STARK verifier, and child-verifier refinements:** `pcs_fri_verify_closedGF`,
   `pcs_fri_verify_closedG`, `verify_shard_closedGF`, `verify_shard_closedG`,
   `verify_shards_closedGF`, `verify_shards_closedG`, `batch_challenges_closedGF`,
   `batch_challenges_closedG`, `verify_batch_closedGF`, `verify_batch_closedG`,
   `verify_batch_at_closedGF`, `verify_batch_at_closedG`, `verifyBatchAtLeafG`,
   `verify_child_observedGF_closed`, `ChildBatchG`, `ChildObservedG`, and
   `verify_child_observedG_closed`.
3. **Concrete representation interface:** `aggrRepIface : Refine.Aggr.RepIface`.
4. **Closed `MultiStark::ix_aggr` child acceptance (bypassing `SliceLeavesGOn`):**
   `ExtClaimsSmall`, `ix_aggr_children_acceptedG_closed`,
   `ix_aggr_children_acceptedG_of_oracleGate`, `ix_aggr_children_weakAcceptedG_closed`,
   `ix_aggr_children_weakAcceptedG_of_sizeLt`, `ix_aggr_goodG_on_extSmall`,
   `ix_aggr_children_acceptedG_of_extSmall`, `ix_aggr_children_weakAcceptedG_of_extSmall`, and
   `ix_aggr_children_weakAcceptedG_of_extSmall_sizeLt`.

## Why Section 4 bypasses `RefineG.AggrSlice.SliceLeavesGOn`

Under `Refine.callBound = 2 ^ 39`, four fields of `RefineG.AggrSlice.SliceLeavesGOn` (inherited
verbatim from `Refine.Aggr.SliceLeaves`, which is not inhabited in this package) cannot be
instantiated in isolation without strengthening the interface:

1. `read_byte_stream` demands `l.length ≤ callBound` (`2 ^ 39`), whereas
   `StarkIO::read_byte_stream` consumes 8 bytes per recursive step, so
   `Refine.Outer.read_byte_stream_bounded` yields `l.length ≤ 8 * callBound + 7` (`2 ^ 42 + 7`).
   (`Blake3::hash` only requires `l.length < 2 ^ 64`.)
2. `read_claims` demands `rb = .nil → (readClaims cb).ok = 1 ∧ ...` without a byte-length bound.
   `ProofDeserialize::read_count` decodes via `UInt64::to_field` (no `< 2 ^ 32` check, modeled by
   `Refine.SysDes.readClaimsLax`), whereas `StarkWire.readCount` rejects counts `≥ 2 ^ 32`. A
   single claim of `2 ^ 32` words (`2 ^ 35 + 16` bytes) fits inside `2 ^ 39` distinct recursive
   calls of `read_claim_vals_n` with `rb = .nil`, yet `(readClaims cb).ok = 0`.
3. `roundtrip` vs. `read_batch`: `roundtrip` asks for
   `readBatchProof pin (WireBridge.ofBytes (encodeProof pin B)) = ⟨1, B, .nil⟩` from `BatchOk`
   alone, which requires `Refine.ProofDes.BatchProofWf (2 ^ 32)`, whereas `read_batch` only yields
   `Refine.ProofDes.BatchProofOk = BatchProofWf (2 ^ 56)` (and `callBound = 2 ^ 39 > 2 ^ 32`).
   `RefineG.AggrSlice.batchProofWf_of_acceptGF` upgrades `BatchProofOk` to `BatchProofWf (2 ^ 32)`
   only after `verifyBatchWithFloorGF` accepts alongside `ClaimsShort (batchClaims B.headers)`.
4. `verify_batchG` vs. `read_batch`: `RefineG.StarkVerifier.verify_batch_refinesGF` requires
   `ClaimsTotalOk (batchClaims B.headers) (2 ^ 32)`, which is established from the verified claims
   list via `assert_same_claims` rather than returned by `read_batch`.

In addition, for Shape 17 (`Aggregation::aggr_dynamic_link`), `aggr_parse_dynamic_link` reads two
32-bit lengths `nin` and `nout` and sets `ext_claim = 1 :: entry_idx :: (pub_inputs ++ pub_outputs)`.
Under `NoBridge` (or `SomeBridge` with `codec ∉ {1, 2}`), `aggr_assert_codec_arity` imposes no
arity cap and `claims_acc` does not cap claim length, so `ext_claim` can reach `2 ^ 32` words
(`2 ^ 35 + 16` bytes, within `callBound = 2 ^ 39`), where `ProofDeserialize::read_count` accepts
while `StarkWire.readCount` rejects. Accordingly, matching
`Refine.Aggr.FixedBindingPrim.DynamicLinkExtRel`, `ix_aggr_children_acceptedG_closed` gives
unconditional `aggrVerifyChildBytesG = 1` and log containment for every pinned child
(`Aggregation::aggr_child_check_env_digest`, where `Lists::length` is asserted equal to `10` or
`18`, forcing `96` or `160` claim bytes), and guards only the `ExternalCheck` disjunct by
`n.2.1.size < 2 ^ 35`. Callers that also assume `ExtClaimsSmall cs` obtain the exact
`RefineG.AggrSlice.IxAggrGoodGOn` instance via `ix_aggr_goodG_on_extSmall`.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace RefineG.Combine

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open StarkWire CompressWrapPure CompressWrapPureG RecursionEntryPure
open Oracle.ObsFnGBridge
open CallsLogBase
open Refine.LenientG
open Refine (Canon natV extV ExtOk FieldArgsBounded callBound
  RepBytes RepNatList RepU64List RepU64List3 RepU64ListList
  RepMerkleCap RepMerkleCapList RepExtList RepExtListList
  RepCommitStepList RepOptIdxList RepFriProof repU64ListList_mono)
open Refine.ProofDes (headersL digestsL countBound)
open Refine.Pcs (RepRound RepPrep RepU8List PcsWf PinsFit pinStage1 pinPrep pcsObs)
open Refine.StarkVerifier (SysOk OodKeyOk HeaderOk MessagesOk ClaimsTotalOk ClaimsShort
  Bounded ShardsCtx RepExt readSystem_extra_ok read_claims_refines_lax
  claimsTotalOk_of_readClaimsLax claimsTotalOk_of_same validBytes_encodeBatchProof
  sys_pinning_refines repSys_of_rep)
open Refine.SysDes (readClaimsLax)
open Refine.Aggr (RepIface avcName readSystemName readClaimsName verifyBatchName
  loadSysName dynLinkName nextCall lastCall streamArg batchArg pinOf childAt checkIdx
  childDec idxOf idxOf_spec wordsV keyDigest Proj8 nextCall_append_left nextCall_append_right
  lastCall_append_left lastCall_append_right lastCall_split nextCall_split
  find?_append_some find?_append_of_none find?_reverse_none repBytes_nil
  ne_of_leaf ne_avc_of_beq_false streamBytes_of_stream
  leafNames leafNames_closed innerNames innerNames_closed InnerSeg avcName_not_inner
  readClaims_body readSystem_body envelope_body AllIn
  obs_calls_mem_of_body obs_calls_mem_of_closed body_of_check
  allowedV allowedA ExternalCheck ofUInt8List_eq_ofBytes
  digestWordsEqNat_self proj8_wordsV keyDigest_canon addrWords_canon EntryLeaves)
open RefineG.AggrSlice (TracePredMono ChildFactsG CheckOkG GoodG IxAggrGoodGOn
  CoreAcceptedG WeakLeafG ChildWeakBridgeG
  verifyBatchBytesCoreG_of_steps verifyBatchBytesCoreGWithLog_snd_of_steps
  aggrVerifyChildBytesGWithLog_snd_subset verifyBatchWithFloorGF_claims_eq
  batchProofWf_of_acceptGF obsG_calls_mem_of_body obsG_calls_mem_of_closed)

open private Refine.StarkVerifier.ofBytes_byteListToUInt8List
  Refine.StarkVerifier.assertSameClaims_lengths
  from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

open private Refine.Aggr.nil_of_load
  from IxCCAiur.Compression.Refine.Aggr.FixedVerifier

open private Refine.Aggr.bytesToAddrClosedNames
  Refine.Aggr.bytesToAddrClosedNames_closed
  Refine.Aggr.not_mem_bytesToAddrClosedNames
  from IxCCAiur.Compression.Refine.Aggr.Dyn

open private RefineG.PcsFri.dropLenU64
  from IxCCAiur.Compression.Oracle.RefG.PcsFriG

open Refine.StarkVerifier (ofBytes_byteListToUInt8List assertSameClaims_lengths)
open Refine.Aggr (nil_of_load bytesToAddrClosedNames bytesToAddrClosedNames_closed
  not_mem_bytesToAddrClosedNames)

/-! ## Section 1: Sampler-Bound Bridge and Callee Instantiations -/

/-- Upgrade `RefineG.Transcript.SampleBoundG` to `RefineG.PcsSmall.SampleBoundG` using the
unconditional query-log inclusion of `RefineG.Transcript.ch_sample_ext_refinesGF`. -/
theorem pcsSmallSampleBoundG_of_transcript {G : ByteOracleFn} {fuel : Nat} {cs : List (Call F)}
    (hs : RefineG.Transcript.SampleBoundG G fuel cs) :
    RefineG.PcsSmall.SampleBoundG G fuel cs := by
  intro st ip op r h h' cs' log' hsub hrep ob
  obtain ⟨ext, hok, hr, hlog⟩ := RefineG.Transcript.ch_sample_ext_refinesGF hrep (hs.mono hsub) ob
  exact ⟨hok, ext, hr, fun _ => hlog⟩

/-- `fun cs _ => RefineG.Transcript.SampleBoundG G fuel cs` is downward closed as a `TracePred`. -/
theorem sampleBoundG_tracePredMono (G : ByteOracleFn) (fuel : Nat) :
    TracePredMono (fun cs _ => RefineG.Transcript.SampleBoundG G fuel cs) :=
  fun hsub _ hs => hs.mono hsub

/-- Closed instantiation of `RefineG.PcsSmall.SmallCalleesG G fuel`. -/
theorem smallCalleesG (G : ByteOracleFn) (fuel : Nat) :
    RefineG.PcsSmall.SmallCalleesG G fuel where
  ch_sample_ext hrep hok ob := by
    obtain ⟨ext, hr, hlog⟩ := RefineG.Transcript.ch_sample_ext_fuel_refinesG fuel hrep hok ob
    exact ⟨ext, hr, fun _ => hlog⟩
  ch_sample_bits hrep hn ob :=
    RefineG.Transcript.ch_sample_bits_refinesG hrep hn ob
  mmcs_verify_multi hcap hrows hl hi hp hlm hok hlens ob :=
    RefineG.Mmcs.mmcs_verify_multi_refinesG hcap hrows hl hi hp hlm hok hlens ob

private theorem canon_of_le_32 {g : Nat} (hg : g ≤ 32) : Canon g := by
  unfold Canon Refine.p Aiur.Library.U32.Goldilocks.modulus
  omega

/-- Closed instantiation of `RefineG.PcsFri.PcsFriCalleesG G fuel cs log` from
`RefineG.Transcript.SampleBoundG G fuel cs`. -/
theorem pcsFriCalleesG (G : ByteOracleFn) (fuel : Nat) (cs : List (Call F))
    (log : List V6Entry) (hs : RefineG.Transcript.SampleBoundG G fuel cs) :
    RefineG.PcsFri.PcsFriCalleesG G fuel cs log where
  sampleExtN := by
    intro n _ _ _ _ _ _ _ _ hsub _ hi ho hl60 hout hn ob _
    obtain ⟨ext, hok, -, -, hrep, hlog⟩ := RefineG.PcsSmall.sample_ext_n_obsGF n hi ho hl60 hout hn
      (pcsSmallSampleBoundG_of_transcript (hs.mono hsub)) ob
    exact ⟨ext, hok, hrep, hlog⟩
  pcsBetas := by
    intro comms _ _ _ _ _ _ _ _ _ _ _ hsub _ hi hc hw hbits hlen hl60 ob _
    obtain ⟨ext, hok, -, hrep, hlog⟩ := RefineG.PcsSmall.pcs_betas_obsGF (smallCalleesG G fuel)
      comms hi hc hw hbits hlen hl60 (pcsSmallSampleBoundG_of_transcript (hs.mono hsub)) ob
    exact ⟨ext, hok, hrep, hlog⟩
  pcsCheckWitness hi hw hbits hl ob _ := by
    obtain ⟨ext, hok, ⟨vi', vo', hr, hi', ho', -⟩, hlog⟩ :=
      RefineG.PcsSmall.pcs_check_witness_refinesG (smallCalleesG G fuel) hi hw hbits hl ob
    exact ⟨ext, hok, ⟨vi', vo', hr, hi', ho'⟩, hlog⟩
  sampleQueryIndices := by
    intro _ n g _ _ _ _ _ _ _ hi ho hl hn hg ob _
    exact RefineG.PcsSmall.sample_query_indices_refinesG (smallCalleesG G fuel) g
      (canon_of_le_32 hg) n hn ⟨hi, ho, hl⟩ ob
  mmcsVerifyMulti hcap hrows hl hi hp hlm hok hlens ob _ := by
    obtain ⟨ext, hr, hlog⟩ :=
      RefineG.Mmcs.mmcs_verify_multi_refinesG hcap hrows hl hi hp hlm hok hlens ob
    exact ⟨ext, fun hr1 => ⟨RefineG.PcsFri.mmcsVerifyMultiG_eq_one_of_natV hr hr1, hlog⟩⟩
  verifyCommitMulti := by
    intro steps _ _ _ _ _ _ _ _ _ _ _ _ _ hst hc hr3 hi hlc hcl hsl hsibs hil hsh hrn hrc hdg ob _
      _
    obtain ⟨-, hok, har, hlog⟩ := RefineG.PcsSmall.verify_commit_multi_refinesG
      (smallCalleesG G fuel) steps hst hc hr3 hi hlc hcl hsl hsibs hil hsh hrn hrc hdg ob
    exact ⟨hok, har, hlog⟩

/-- Closed instantiation of `RefineG.StarkVerifier.SvCalleesG G fuel` at
`RefineG.Transcript.SampleBoundG G fuel`. -/
theorem svCalleesG (G : ByteOracleFn) (fuel : Nat) :
    RefineG.StarkVerifier.SvCalleesG G fuel (RefineG.Transcript.SampleBoundG G fuel) where
  sb_mono := RefineG.Transcript.SampleBoundG.mono
  batchFs htl hcap hH hM hHok hHn hMok hbinp _ hsamp ob := by
    obtain ⟨ext, hok, -, hrep, hlog⟩ := RefineG.Transcript.batch_fiat_shamir_refinesGF
      htl hcap hH hM hHok hHn hMok hbinp hsamp ob
    exact ⟨ext, hok, fun _ => hlog, hrep⟩
  pinnedFs htl hcap hH hM hP hHok hHn hMok hbinp hpinp hb hsamp ob := by
    obtain ⟨ext, hok, -, hrep, hlog⟩ := RefineG.Transcript.pinned_fiat_shamir_refinesGF
      htl hcap hH hM hP hHok hHn hMok hbinp hpinp hb hsamp ob
    exact ⟨ext, hok, fun _ => hlog, hrep⟩
  shardFs hi hsh hs2 hq ha hsinp _ hsamp ob := by
    obtain ⟨ext, hok, -, hrep, hlog⟩ := RefineG.Transcript.shard_fiat_shamir_refinesGF
      hi hsh hs2 hq ha hsinp hsamp ob
    exact ⟨ext, hok, fun _ => hlog, hrep⟩
  pcsFri := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs log
      hin hs1 hs2 hq hpo hop hs1c hs2c hqc hpc hpi hld hzeta hz0 hmp hfp hnc hnc28 hlb hnq hcb hqb
      hpin wf hobs hb hsamp ob
    obtain ⟨ext, h01, hfit, hok⟩ := RefineG.PcsFri.pcs_fri_verify_refinesGF
      (pcsFriCalleesG G fuel cs log hsamp) hin hs1 hs2 hq hpo hop hs1c hs2c hqc hpc hpi hld hzeta
      hz0 hmp hfp hnc hnc28 hlb hnq hcb hqb hpin wf hobs hb ob
    exact ⟨ext, h01, hfit, fun hr1 => ⟨(hok hr1).1, fun hle => ((hok hr1).2 hle).2⟩⟩

/-! ## Section 2: Callback-Free PCS, STARK Verifier, and Child-Verifier Refinements -/

/-- Callback-free oracle-parametric lenient refinement of `Pcs::pcs_fri_verify`. -/
theorem pcs_fri_verify_closedGF {G : ByteOracleFn} {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hnq : Canon numQueries)
    (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32) (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs)
    (ob : ObsFnV6 W G "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs log) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
        (fuel ≤ 64 →
          pcsFriVerifyG G postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
            (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
            zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
          ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
            qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
            logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0).2,
            e ∈ log)) :=
  RefineG.PcsFri.pcs_fri_verify_refinesGF (pcsFriCalleesG G fuel cs log hsamp) hin hs1 hs2 hq hpo
    hop hs1c hs2c hqc hpc hpi hld hzeta hz0 hmp hfp hnc hnc28 hlb hnq hcb hqb hpin wf hobs hb ob

/-- Callback-free strict (`fuel = 64`) refinement of `Pcs::pcs_fri_verify`. -/
theorem pcs_fri_verify_closedG {G : ByteOracleFn}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hnq : Canon numQueries)
    (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32) (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound)
    (hsamp : RefineG.Transcript.SampleBoundG G 64 cs)
    (ob : ObsFnV6 W G "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs log) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyG G postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
        ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
          qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
          logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0).2,
          e ∈ log) :=
  RefineG.PcsFri.pcs_fri_verify_refinesG (pcsFriCalleesG G 64 cs log hsamp) hin hs1 hs2 hq hpo
    hop hs1c hs2c hqc hpc hpi hld hzeta hz0 hmp hfp hnc hnc28 hlb hnq hcb hqb hpin wf hobs hb ob

/-- Callback-free oracle-parametric lenient refinement of `StarkVerifier::verify_shard`. -/
theorem verify_shard_closedGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : Refine.ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log) :=
  RefineG.StarkVerifier.verify_shard_refinesGF (svCalleesG G fuel) hS hSok hOod hS2w hHd wfHd
    hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp

/-- Callback-free strict (`fuel = 64`) refinement of `StarkVerifier::verify_shard`. -/
theorem verify_shard_closedG {G : ByteOracleFn}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : Refine.ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log :=
  RefineG.StarkVerifier.verify_shard_refinesG (svCalleesG G 64) hS hSok hOod hS2w hHd wfHd
    hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp

/-- Callback-free oracle-parametric lenient refinement of `StarkVerifier::verify_shards`. -/
theorem verify_shards_closedGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hInpLen : byteListLen inp < 2 ^ 58)
    (hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : RepExt h acc av)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2,
          e ∈ log) :=
  RefineG.StarkVerifier.verify_shards_refinesGF (svCalleesG G fuel) ctx hOod hS2w hInpLen hPinsAll
    hsh hacc ob hb hsamp

/-- Callback-free strict (`fuel = 64`) refinement of `StarkVerifier::verify_shards`. -/
theorem verify_shards_closedG {G : ByteOracleFn}
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hInpLen : byteListLen inp < 2 ^ 58)
    (hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : RepExt h acc av)
    (ob : ObsFnV6 W G "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorG G 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorG G 1 S H P N shard inp lch fch z0 acc).lastAcc r ∧
      ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H P N shard inp lch fch z0 acc).2, e ∈ log :=
  RefineG.StarkVerifier.verify_shards_refinesG (svCalleesG G 64) ctx hOod hS2w hInpLen hPinsAll
    hsh hacc ob hb hsamp

/-- Callback-free oracle-parametric lenient refinement of `StarkVerifier::batch_challenges`. -/
theorem batch_challenges_closedGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv hv mv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hHr : Refine.RepShardHeaderList h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, HeaderOk hd)
    (hMr : Refine.RepBatchMessageList h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hNr : Refine.RepOpenedRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (ob : ObsFnV6 W G "StarkVerifier::batch_challenges" [sv, hv, mv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ (batchChallengesGF G fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (batchChallengesGF G fuel S H M N).z0 zv ∧
        RepExt h' (batchChallengesGF G fuel S H M N).lch lv ∧
        RepExt h' (batchChallengesGF G fuel S H M N).fch fv ∧
        RepBytes h' (batchChallengesGF G fuel S H M N).input iv :=
  RefineG.StarkVerifier.batch_challenges_refinesGF (svCalleesG G fuel) hSr hSok hHr hHlen hHok hMr
    hMok hBinp hNr wfN ob hb hsamp

/-- Callback-free strict (`fuel = 64`) refinement of `StarkVerifier::batch_challenges`. -/
theorem batch_challenges_closedG {G : ByteOracleFn}
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv hv mv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hHr : Refine.RepShardHeaderList h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, HeaderOk hd)
    (hMr : Refine.RepBatchMessageList h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hNr : Refine.RepOpenedRound h N nv) (wfN : Refine.ProofDes.PinnedWf countBound S.params.pinning N)
    (ob : ObsFnV6 W G "StarkVerifier::batch_challenges" [sv, hv, mv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧ (batchChallengesG G S H M N).ok = 1 ∧
      byteListLen (batchChallengesG G S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      (∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (batchChallengesG G S H M N).z0 zv ∧
        RepExt h' (batchChallengesG G S H M N).lch lv ∧
        RepExt h' (batchChallengesG G S H M N).fch fv ∧
        RepBytes h' (batchChallengesG G S H M N).input iv :=
  RefineG.StarkVerifier.batch_challenges_refinesG (svCalleesG G 64) hSr hSok hHr hHlen hHok hMr
    hMok hBinp hNr wfN ob hb hsamp

/-- Callback-free oracle-parametric lenient refinement of `StarkVerifier::verify_batch`. -/
theorem verify_batch_closedGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : Refine.ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 S B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log) :=
  RefineG.StarkVerifier.verify_batch_refinesGF (svCalleesG G fuel) hSr hSok hOod hS2w hTlLen
    hCapLen hBr hBok hClTotal ob hb hsamp

/-- Callback-free strict (`fuel = 64`) refinement of `StarkVerifier::verify_batch`. -/
theorem verify_batch_closedG {G : ByteOracleFn}
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : Refine.ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch" [sv, bv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorG G 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorG G 1 S B).claims r ∧
      ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log :=
  RefineG.StarkVerifier.verify_batch_refinesG (svCalleesG G 64) hSr hSok hOod hS2w hTlLen
    hCapLen hBr hBok hClTotal ob hb hsamp

/-- Callback-free oracle-parametric lenient refinement of `StarkVerifier::verify_batch_at`. -/
theorem verify_batch_at_closedGF {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorGF G fuel 1 S B).claims C = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log) :=
  RefineG.StarkVerifier.verify_batch_at_refinesGF (svCalleesG G fuel) hS hSok hOod hS2w hTlLen
    hCapLen hC hCtotal ob hb hsamp

/-- Callback-free strict (`fuel = 64`) refinement of `StarkVerifier::verify_batch_at`. -/
theorem verify_batch_at_closedG {G : ByteOracleFn}
    {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log)
    (hb : Bounded cs) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorG G 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorG G 1 S B).claims C = 1 ∧
        ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log :=
  RefineG.StarkVerifier.verify_batch_at_refinesG (svCalleesG G 64) hS hSok hOod hS2w hTlLen
    hCapLen hC hCtotal ob hb hsamp

/-- Closed instantiation of `RefineG.AggrSlice.VerifyBatchAtLeafG G fuel` at
`RefineG.Transcript.SampleBoundG G fuel`. -/
theorem verifyBatchAtLeafG (G : ByteOracleFn) (fuel : Nat) :
    RefineG.AggrSlice.VerifyBatchAtLeafG G fuel
      (fun cs _ => RefineG.Transcript.SampleBoundG G fuel cs) where
  verify_batch_atG hS hSok hOod hS2w hTlLen hCapLen hC hCtotal ob hb hsamp :=
    verify_batch_at_closedGF hS hSok hOod hS2w hTlLen hCapLen hC hCtotal ob hb hsamp

/-- Callback-free oracle-parametric lenient observation of `Aggregation::aggr_verify_child`. -/
theorem verify_child_observedGF_closed {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {sv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (WireBridge.ofBytes kb.data.toList)).val sv)
    (hsamp : RefineG.Transcript.SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ RefineG.AggrSlice.ChildObservedGF G fuel kb h' r log :=
  RefineG.AggrSlice.verify_child_observedGF (verifyBatchAtLeafG G fuel)
    (sampleBoundG_tracePredMono G fuel) ob hb hsys hrs hsamp

/-- Strict (`fuel = 64`) counterpart of `RefineG.AggrSlice.ChildBatchGF`, targeting
`CompressWrapPureG.verifyBatchWithFloorG G 1` and `CompressWrapPureG.verifyBatchBytesCoreG G 1`. -/
def ChildBatchG (G : ByteOracleFn) (kb cb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  let k := WireBridge.ofBytes kb.data.toList
  let c := WireBridge.ofBytes cb.data.toList
  (readClaims c).ok = 1 ∧ RepU64ListList h (readClaims c).val r ∧
  ∃ (B : BatchProof) (pb : ByteArray),
    Refine.ProofDes.BatchProofOk (readSystem k).val.params.pinning B ∧
    (verifyBatchWithFloorG G 1 (readSystem k).val B).ok = 1 ∧
    assertSameClaims (batchClaims B.headers) (readClaims c).val = 1 ∧
    readBatchProof (readSystem k).val.params.pinning (WireBridge.ofBytes pb.data.toList) =
      { ok := 1, val := B, rest := .nil } ∧
    verifyBatchBytesCoreG G 1 k c (WireBridge.ofBytes pb.data.toList) = 1 ∧
    ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 k c (WireBridge.ofBytes pb.data.toList)).2, e ∈ log

/-- Strict (`fuel = 64`) counterpart of `RefineG.AggrSlice.ChildObservedGF`. -/
def ChildObservedG (G : ByteOracleFn) (kb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
    RepU64ListList h (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
    (cb.size < 2 ^ 35 → ChildBatchG G kb cb h r log)

/-- Callback-free strict (`fuel = 64`) observation of `Aggregation::aggr_verify_child`. -/
theorem verify_child_observedG_closed {G : ByteOracleFn}
    {kb : ByteArray} {sv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (WireBridge.ofBytes kb.data.toList)).val sv)
    (hsamp : RefineG.Transcript.SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧ ChildObservedG G kb h' r log := by
  obtain ⟨ext, cb, hsz, hok, hrest, hrep, hcb⟩ :=
    verify_child_observedGF_closed (fuel := 64) ob hb hsys hrs hsamp
  refine ⟨ext, cb, hsz, hok, hrest, hrep, fun hsmall => ?_⟩
  obtain ⟨hc, hcr, B, pb, hbok, hvb, hsame, hrb, hcore, hlog⟩ := hcb hsmall
  rw [verifyBatchWithFloorGF_64 G] at hvb
  rw [verifyBatchBytesCoreGF_64 G] at hcore
  exact ⟨hc, hcr, B, pb, hbok, hvb, hsame, hrb, hcore, hlog (Nat.le_refl 64)⟩

/-! ## Section 3: Concrete Aggregation Representation Interface -/

/-- Concrete `Refine.Aggr.RepIface` backed by `Refine.RepSys`, `Refine.RepBatch`,
`Refine.ProofDes.BatchProofOk`, `Refine.absBatch`, and canonical `StarkWire.encodeBatchProof`. -/
def aggrRepIface : RepIface where
  RepSys := Refine.RepSys
  RepBatch := Refine.RepBatch
  BatchOk := Refine.ProofDes.BatchProofOk
  absBatch := Refine.absBatch
  encodeProof pin B := CompressWrapSpec.byteListToUInt8List (encodeBatchProof pin B)

/-! ## Section 4: Direct Closed `MultiStark::ix_aggr` Child Refinement -/

/-- Every external child check (Shape 17, `Aggregation::aggr_dynamic_link`) in `cs` has a claims
byte stream strictly shorter than `2 ^ 35` bytes, matching the strict-parser threshold of
`StarkWire.readClaims` (`< 2 ^ 32` words). -/
def ExtClaimsSmall (cs : List (Call F)) : Prop :=
  ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
    ExternalCheck cs i → (childDec aggrRepIface cs i).2.1.size < 2 ^ 35

private theorem forall₂_left_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hr⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

private theorem encodeProof_roundtrip {G : ByteOracleFn} {kb cb : List UInt8} {B : BatchProof}
    (hSys : (readSystem (WireBridge.ofBytes kb)).ok = 1)
    (hBok : Refine.ProofDes.BatchProofOk (readSystem (WireBridge.ofBytes kb)).val.params.pinning B)
    (hAcc : (verifyBatchWithFloorG G 1 (readSystem (WireBridge.ofBytes kb)).val B).ok = 1)
    (hSame : assertSameClaims
      (verifyBatchWithFloorG G 1 (readSystem (WireBridge.ofBytes kb)).val B).claims
      (readClaims (WireBridge.ofBytes cb)).val = 1)
    (hShort : ClaimsShort (readClaims (WireBridge.ofBytes cb)).val) :
    readBatchProof (pinOf kb)
      (WireBridge.ofBytes (aggrRepIface.encodeProof (pinOf kb) B)) = ⟨1, B, .nil⟩ := by
  obtain ⟨hSok, -, hS2w, -, -⟩ := readSystem_extra_ok hSys
  rw [← verifyBatchWithFloorGF_64 G] at hAcc hSame
  have hBclaims := verifyBatchWithFloorGF_claims_eq hAcc
  rw [hBclaims] at hSame
  have hBshort : ClaimsShort (batchClaims B.headers) := by
    have hfa := assertSameClaims_lengths _ _ hSame
    refine ⟨by rw [hfa.length_eq]; exact hShort.1, fun c hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := forall₂_left_mem hfa hc
    rw [heq]; exact hShort.2 c' hc'
  have wf32 := batchProofWf_of_acceptGF hAcc hSok hS2w hBshort hBok
  have hrt := Refine.ProofDes.readBatchProof_encode (le_refl (2 ^ 32)) wf32
  have hvb := validBytes_encodeBatchProof wf32
  have hpb : WireBridge.ofBytes (aggrRepIface.encodeProof (pinOf kb) B) =
      encodeBatchProof (pinOf kb) B := ofBytes_byteListToUInt8List hvb
  rw [hpb]
  exact hrt

private theorem core_log_subset {G : ByteOracleFn} {kb cb pb : List UInt8}
    {B : BatchProof} {log' : List V6Entry}
    (hsys : (readSystem (WireBridge.ofBytes kb)).ok = 1)
    (hcok : (readClaims (WireBridge.ofBytes cb)).ok = 1)
    (hrt : readBatchProof (pinOf kb) (WireBridge.ofBytes pb) = ⟨1, B, .nil⟩)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1
        (readSystem (WireBridge.ofBytes kb)).val B).2, e ∈ log') :
    ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes pb)).2, e ∈ log' := by
  intro e he
  dsimp only [pinOf] at hrt
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hcok hrt] at he
  exact hsub e he

private theorem infix_left_self {α : Type} (a b : List α) : a <:+: a ++ b :=
  (List.prefix_append a b).isInfix

private theorem infix_right_self {α : Type} (a b : List α) : b <:+: a ++ b :=
  (List.suffix_append a b).isInfix

private theorem infix_assoc_l {α : Type} {a b c d : List α} (h : a <:+: b ++ (c ++ d)) :
    a <:+: (b ++ c) ++ d := by
  simpa [List.append_assoc] using h

private theorem infix_of_append_right {α : Type} {a b c : List α} (h : a <:+: c) :
    a <:+: b ++ c :=
  h.trans (List.suffix_append b c).isInfix

local macro "solve_log_infix" : tactic =>
  `(tactic| (
    repeat (first
      | exact List.infix_rfl
      | exact infix_left_self _ _
      | exact infix_right_self _ _
      | refine infix_assoc_l ?_
      | refine infix_of_append_right ?_)
    done))

private theorem leafNames_v6Free : leafNames.all (fun n => !v6IsOracle n) = true := by
  decide +kernel

private theorem v6IsOracle_false_of_leaf {n : String} (hn : n ∈ leafNames) :
    v6IsOracle n = false := by
  have h := List.all_eq_true.mp leafNames_v6Free n hn
  simpa using h

private theorem drop_leaf {G : ByteOracleFn} {name : String}
    (hn : name ∈ leafNames) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs :=
  (obsFnG_v6_toObsFn_of_no_oracle ob (v6IsOracle_false_of_leaf hn) fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_closed leafNames_closed ob hn c hc)).1

private theorem drop_leafBody {G : ByteOracleFn} {name : String}
    (hroot : v6IsOracle name = false) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hbody : ∀ types locals expr, W.prepare name args = .ok (types, locals, expr) →
      AllIn (· ∈ leafNames) (sourceCalls types expr)) :
    ObsFn W name args h r h' cs :=
  (obsFnG_v6_toObsFn_of_no_oracle ob hroot fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_body leafNames_closed ob hbody c hc)).1

private theorem aggr_read_address_body (args : List (SourceValue F)) :
    ∀ types locals expr, W.prepare "Aggregation::aggr_read_address" args =
      .ok (types, locals, expr) → AllIn (· ∈ leafNames) (sourceCalls types expr) :=
  body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_read_address.lookup
    (by decide +kernel) args

private theorem aggr_pack_address_body (args : List (SourceValue F)) :
    ∀ types locals expr, W.prepare "Aggregation::aggr_pack_address" args =
      .ok (types, locals, expr) → AllIn (· ∈ leafNames) (sourceCalls types expr) :=
  body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_pack_address.lookup
    (by decide +kernel) args

private theorem innerSeg_of_obsG {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hn : name ∈ innerNames) : InnerSeg cs :=
  obsG_calls_mem_of_closed innerNames_closed ob hn

local macro "inner_segG" : tactic =>
  `(tactic| repeat (first
    | exact InnerSeg.nil
    | refine InnerSeg.append ?_ ?_
    | refine InnerSeg.cons (by dsimp only; decide +kernel) ?_
    | exact innerSeg_of_obsG (by assumption) (by decide +kernel)))

private theorem pack_hash_closed {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F}
    (hs : Stream h l s) (hl : l.length < 2 ^ 64)
    (evh : EvalFn W "Blake3::hash" [s] h d h1)
    (evp : EvalFn W "Blake3::pack_digest" [d] h1 r h2) :
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l) :=
  Refine.Aggregation.pack_hash_spec hs hl evh evp

private def ExtCheckOkG (G : ByteOracleFn) (dV dA : SourceValue F)
    (cs : List (Call F)) (log : List V6Entry) (j : Nat) : Prop :=
  CheckOkG aggrRepIface G dV dA cs log j ∨
    (∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
      cE.name = dynLinkName) ∧
    ∃ (cK cC : Call F) (kb cb : List UInt8),
      lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
      nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
      2 ^ 35 ≤ cb.length

private def ExtGoodG (G : ByteOracleFn) (dV dA : SourceValue F)
    (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → ExtCheckOkG G dV dA cs log j

private theorem extCheckOkG_mono_log {G : ByteOracleFn} {dV dA : SourceValue F}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry} {j : Nat}
    (h : ExtCheckOkG G dV dA cs log₁ j) (hinf : log₁ <:+: log₂) :
    ExtCheckOkG G dV dA cs log₂ j :=
  h.elim (fun h => Or.inl (h.mono_log hinf)) Or.inr

private theorem extGoodG_mono_log {G : ByteOracleFn} {dV dA : SourceValue F}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry}
    (h : ExtGoodG G dV dA cs log₁) (hinf : log₁ <:+: log₂) :
    ExtGoodG G dV dA cs log₂ :=
  fun j c hc hn => extCheckOkG_mono_log (h j c hc hn) hinf

private theorem extCheckOkG_append_left {G : ByteOracleFn} {dV dA : SourceValue F}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat} (hj : j < l.length)
    (h : ExtCheckOkG G dV dA l log j) : ExtCheckOkG G dV dA (l ++ r) log j := by
  rcases h with h | ⟨⟨cE, hE, hEn⟩, cK, cC, kb, cb, h1, h2, h3, h4, hge⟩
  · exact Or.inl (h.append_left hj)
  · exact Or.inr ⟨⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hEn⟩,
      cK, cC, kb, cb, by rw [lastCall_append_left hj.le]; exact h1, h2,
      nextCall_append_left hj h3, h4, hge⟩

private theorem extCheckOkG_append_right {G : ByteOracleFn} {dV dA : SourceValue F}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat}
    (h : ExtCheckOkG G dV dA r log j) : ExtCheckOkG G dV dA (l ++ r) log (l.length + j) := by
  rcases h with h | ⟨⟨cE, hE, hEn⟩, cK, cC, kb, cb, h1, h2, h3, h4, hge⟩
  · exact Or.inl h.append_right
  · exact Or.inr ⟨⟨cE, lastCall_append_right hE, hEn⟩,
      cK, cC, kb, cb, lastCall_append_right h1, h2,
      by rw [nextCall_append_right]; exact h3, h4, hge⟩

private theorem extGoodG_append {G : ByteOracleFn} {dV dA : SourceValue F}
    {l r : List (Call F)} {log : List V6Entry}
    (hl : ExtGoodG G dV dA l log) (hr : ExtGoodG G dV dA r log) :
    ExtGoodG G dV dA (l ++ r) log := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact extCheckOkG_append_left hj (hl j c hc hn)
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact extCheckOkG_append_right (hr k c hc hn)

private theorem extGoodG_nil (G : ByteOracleFn) (dV dA : SourceValue F) (log : List V6Entry) :
    ExtGoodG G dV dA [] log :=
  fun _ _ hc _ => by simp at hc

private theorem extGoodG_of_forall {G : ByteOracleFn} {dV dA : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry} (h : ∀ c ∈ cs, c.name ≠ avcName) :
    ExtGoodG G dV dA cs log :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

private theorem extGoodG_cons {G : ByteOracleFn} {dV dA : SourceValue F}
    {c : Call F} {cs : List (Call F)} {log : List V6Entry}
    (hc : c.name ≠ avcName) (h : ExtGoodG G dV dA cs log) : ExtGoodG G dV dA (c :: cs) log := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact extGoodG_append (extGoodG_of_forall (by simpa using hc)) h

private theorem extGoodG_of_inner {G : ByteOracleFn} {dV dA : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry} (h : InnerSeg cs) : ExtGoodG G dV dA cs log :=
  extGoodG_of_forall fun c hc he => avcName_not_inner (he ▸ h c hc)

private theorem extGoodG_of_split {G : ByteOracleFn} {dV dA : SourceValue F}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ∀ x ∈ post, x.name ≠ avcName)
    (hok : ExtCheckOkG G dV dA (pre ++ c :: post) log pre.length) :
    ExtGoodG G dV dA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hx
    exact absurd hn (hpost x (List.mem_of_getElem? hx))

private theorem extGoodG_of_split' {G : ByteOracleFn} {dV dA : SourceValue F}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ExtGoodG G dV dA post log)
    (hok : ExtCheckOkG G dV dA (pre ++ c :: post) log pre.length) :
    ExtGoodG G dV dA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · obtain ⟨k, rfl⟩ : ∃ k, j = (pre ++ [c]).length + k := ⟨j - pre.length - 1, by simp; omega⟩
    have hl : pre ++ c :: post = (pre ++ [c]) ++ post := by simp
    rw [hl] at hx ⊢
    rw [List.getElem?_append_right (by omega),
      show (pre ++ [c]).length + k - (pre ++ [c]).length = k by omega] at hx
    exact extCheckOkG_append_right (hpost k x hx hn)

private theorem verify_batch_at_segG_closed {G : ByteOracleFn}
    {sysV idx len claimsV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList} {y : U64ListList}
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sysV, idx, len, claimsV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs)
    (hsys : (readSystem kb).ok = 1) (hrs : Refine.RepSys h (readSystem kb).val sysV)
    (hy : RepU64ListList h y claimsV) (hytotal : ClaimsTotalOk y (2 ^ 32)) :
    Heap.Extends h h' ∧ ∃ (cB : Call F) (B : BatchProof),
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg aggrRepIface cB = some B ∧
      Refine.ProofDes.BatchProofOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims y = 1 ∧
      ∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
        cB.args = [sysV, bv] ∧ Refine.RepSys cB.heap (readSystem kb).val sysV ∧
        Refine.RepBatch cB.heap B bv ∧
        ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
        FieldArgsBounded cs' callBound ∧
        log' <:+: log ∧
        (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log') := by
  obtain ⟨hSok, hOod, hS2w, hTlLen, hCapLen⟩ := readSystem_extra_ok hsys
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ob with
    ⟨m3, cs2, lg2, vpin, m1, cs1, lg1, batch, stop, vsum, found, m4, cs3, lg3,
      vas, m5, cs4, lg4, evp, evr, hadd, -, evv, eva, -, -, rfl, hcalls, hlog⟩
  subst hcalls hlog
  obtain ⟨i, rfl⟩ : ∃ i, idx = .field i := by
    cases idx <;> simp [evalBinOp] at hadd ⊢
  have evp0 := drop_leaf (by decide +kernel) evp
  have evr0 := drop_leaf (by decide +kernel) evr
  have eva0 := drop_leaf (by decide +kernel) eva
  obtain ⟨rfl, rfl⟩ := sys_pinning_refines (repSys_of_rep hrs) evp0
  have hpinC : Canon (readSystem kb).val.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : Refine.p = 18446744069414584321 := rfl
    unfold Canon; omega
  obtain ⟨e2, B, bv, hok, hrb, hbt⟩ := Refine.ProofDes.read_batch_shape_rep hpinC evr0.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbt
  obtain ⟨rfl, -⟩ := hbt
  have hrs2 := Refine.repSys_mono e2 hrs
  obtain ⟨e3', hcl'⟩ := RefineG.StarkVerifier.verify_batch_claims_refinesG hrb evv
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines eva0.erase hcl'
    (repU64ListList_mono (e2.trans e3') hy)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    claimsTotalOk_of_same hsame1 hytotal
  have hinf3 : lg3 <:+: lg1 ++ (lg2 ++ (lg3 ++ lg4)) := by solve_log_infix
  have hfb3 : FieldArgsBounded cs3 callBound := hb.mono fun x hx => by simp [hx]
  have hs3 : RefineG.Transcript.SampleBoundG G 64 cs3 := hsamp.mono fun x hx => by simp [hx]
  obtain ⟨e3, hvok, hrc, hlog3⟩ := verify_batch_closedG hrs2 hSok hOod hS2w hTlLen hCapLen hrb hok
    hBtotal evv hfb3 hs3
  obtain ⟨-, hasc, -⟩ := Refine.Mmcs.assert_same_claims_refines eva0.erase hrc
    (repU64ListList_mono (e2.trans e3) hy)
  have hl1 := obs_calls_mem_of_closed leafNames_closed evp0 (by decide +kernel)
  have hl2 := obs_calls_mem_of_closed leafNames_closed evr0 (by decide +kernel)
  refine ⟨e2.trans (e3.trans eva0.heap_extends),
    ⟨"StarkVerifier::verify_batch", [sysV, batch], m3⟩, B, ?_, ?_, hok, hvok, hasc,
    batch, _, _, _, _, rfl, hrs2, hrb, evv, hfb3, hinf3, hlog3⟩
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl1 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl2 c hc)).2.2.2.1),
      List.find?_cons_of_pos (by simp [verifyBatchName])]
  · simp [batchArg, aggrRepIface, Refine.absBatch_sound hrb]

private theorem verify_child_segG_closed {G : ByteOracleFn}
    {sysV keyV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : RefineG.Transcript.SampleBoundG G 64 cs)
    (hsys : (readSystem kb).ok = 1) (hrs : Refine.RepSys h (readSystem kb).val sysV) :
    Heap.Extends h h' ∧ ∃ (cC : Call F) (cb : List UInt8),
      cs.find? (·.name == readClaimsName) = some cC ∧ streamArg cC = some cb ∧
      cb.length ≤ 8 * callBound + 7 ∧
      (readClaimsLax (WireBridge.ofBytes cb)).ok = 1 ∧
      (readClaimsLax (WireBridge.ofBytes cb)).rest = .nil ∧
      RepU64ListList h' (readClaimsLax (WireBridge.ofBytes cb)).val r ∧
      InnerSeg cs ∧
      (cb.length < 2 ^ 35 →
        ∃ (cB : Call F) (B : BatchProof),
          cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg aggrRepIface cB = some B ∧
          (readClaims (WireBridge.ofBytes cb)).ok = 1 ∧
          RepU64ListList h' (readClaims (WireBridge.ofBytes cb)).val r ∧
          ClaimsShort (readClaims (WireBridge.ofBytes cb)).val ∧
          Refine.ProofDes.BatchProofOk (readSystem kb).val.params.pinning B ∧
          (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
          assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims
            (readClaims (WireBridge.ofBytes cb)).val = 1 ∧
          ∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
            cB.args = [sysV, bv] ∧ Refine.RepSys cB.heap (readSystem kb).val sysV ∧
            Refine.RepBatch cB.heap B bv ∧
            ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
            FieldArgsBounded cs' callBound ∧
            log' <:+: log ∧
            (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log')) := by
  have hin : InnerSeg cs := fun c hc =>
    obsG_calls_mem_of_body innerNames_closed ob
      (body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_verify_child.lookup
        (by decide +kernel) _) c hc
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG rfl ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, lg3, m4, cs4, lg4, cv, restV, v6, m6, cs6, lg6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev30 := drop_leaf (by decide +kernel) ev3
  have ev40 := drop_leafBody rfl ev4 (readClaims_body _)
  obtain ⟨e3, l, hl, hs⟩ := Refine.Outer.read_byte_stream_bounded ev30
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, hc, cv', restV', ht, hrep, hr⟩ :=
    read_claims_refines_lax ev40 (show RepBytes m3 (WireBridge.ofBytes l) v3 from ⟨l, rfl, hs⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have hnil := nil_of_load hr ld5
  have ext6 := obsFnG_v6_heap_extends ev6
  have hl3 := obs_calls_mem_of_closed leafNames_closed ev30 (by decide +kernel)
  have hl4 := obs_calls_mem_of_body leafNames_closed ev40 (readClaims_body _)
  refine ⟨e3.trans (e4.trans ext6), ⟨"StarkVerifier::read_claims", [v3], m3⟩, l, ?_,
    by simp [streamArg, streamBytes_of_stream hs], hl, hc, hnil,
    repU64ListList_mono ext6 hrep, hin, ?_⟩
  · rw [List.find?_cons_of_neg (by simp [readClaimsName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.1),
      List.find?_cons_of_pos (by simp [readClaimsName])]
  · intro hsmall
    have hcl := Refine.SysDes.readClaims_of_lax hc hnil hsmall
    have hct := claimsTotalOk_of_readClaimsLax hc hnil hsmall
    have hinf6 : lg6 <:+: lg3 ++ (lg4 ++ lg6) := by solve_log_infix
    obtain ⟨e6, cB, B, hfind, hbatch, hok, hvok, hasc, bv, r', h'', cs', log', hargs, hrs6, hrb6,
      hev6, hb6, hli6, hsub6⟩ :=
      verify_batch_at_segG_closed ev6 (hb.mono fun x hx => by simp [hx])
        (hsamp.mono fun x hx => by simp [hx]) hsys (Refine.repSys_mono (e3.trans e4) hrs) hrep hct
    rw [← hcl] at hc hrep hct hasc
    refine ⟨cB, B, ?_, hbatch, hc, repU64ListList_mono e6 hrep, hct.toShort, hok, hvok, hasc,
      bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinf6, hsub6⟩
    rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl4 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]), hfind]

private theorem load_sys_segG_closed {G : ByteOracleFn}
    {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cK : Call F) (kb : List UInt8),
      cs.reverse.find? (·.name == readSystemName) = some cK ∧ streamArg cK = some kb ∧
      (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧
      Refine.RepSys h' (readSystem (WireBridge.ofBytes kb)).val r ∧
      (Proj8 (keyDigest kb) dv ∨ Proj8 (keyDigest kb) da) ∧
      ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName := by
  have hall : ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
    obsG_calls_mem_of_body Refine.Aggr.closed_leaf_readSystem ob fun _ _ _ hp =>
      (body_of_check (L := readSystemName :: leafNames)
        MultiStarkSource.Aggregate.Aggregation.aggr_load_sys.lookup (by decide +kernel) _ _ _ _
        hp).mono fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obsG rfl ob with
    ⟨k, sidx, slen, vb, m1, cs1, lg1, vd, mp, csP, lgP, vh, mh, csH, lgH,
      vseg, mseg, csSeg, lgSeg, m7, cs7, lg7, sys, srest,
      -, -, ev1, evh, evp, hseg, evs, ld, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev10 := drop_leaf (by decide +kernel) ev1
  have evh0 := drop_leaf (by decide +kernel) evh
  have evp0 := drop_leaf (by decide +kernel) evp
  have evs0 := drop_leafBody rfl evs (readSystem_body _)
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded ev10
    (hb.mono fun x hx => by simp [hx])
  have hlt64 : l.length < 2 ^ 64 := lt_of_le_of_lt hll (by decide)
  obtain ⟨ep, rfl⟩ := pack_hash_closed hs hlt64 evh0.erase evp0.erase
  obtain ⟨hpin, rfl, ed, rfl⟩ : (Proj8 (keyDigest l) dv ∨ Proj8 (keyDigest l) da) ∧ mseg = mp ∧
      ∃ ed, csSeg = [⟨"Aggregation::aggr_assert_digest", [wordsV (keyDigest l), ed], mp⟩] := by
    cases hseg with
    | n0 cs' lg' _ ev hc _ =>
      obtain ⟨hp, rfl, rfl⟩ := Refine.Aggr.assert_digest_proj (drop_leaf (by decide +kernel) ev)
      exact ⟨Or.inl hp, rfl, _, hc⟩
    | other cs' lg' _ ev hc _ =>
      obtain ⟨hp, rfl, rfl⟩ := Refine.Aggr.assert_digest_proj (drop_leaf (by decide +kernel) ev)
      exact ⟨Or.inr hp, rfl, _, hc⟩
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ :=
    Refine.SystemDeserialize.read_system_refines evs0.erase ⟨l, rfl, hs'⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hok, hrep⟩ := himp rfl
  have hl7 := obs_calls_mem_of_body leafNames_closed evs0 (readSystem_body _)
  have hn7 : cs7.reverse.find? (·.name == readSystemName) = none :=
    List.find?_eq_none.2 fun c hc => by
      simpa using (ne_of_leaf (hl7 c (List.mem_reverse.1 hc))).2.1
  refine ⟨e1.trans (ep.trans e7), ⟨"SystemDeserialize::read_system", [vb], mseg⟩, l, ?_,
    by simp [streamArg, streamBytes_of_stream hs'], hok, hrep, hpin, hall⟩
  simp only [readSystemName] at hn7 ⊢
  simp [List.reverse_append, List.find?_append, hn7]

private theorem only_claim_okG {G : ByteOracleFn} {cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {xss : U64ListList}
    (ev : ObsFnV6 W G "Aggregation::aggr_only_claim" [cv] h r h' cs log)
    (hrep : RepU64ListList h xss cv) : (AggregatePure.aggrOnlyClaim xss).ok = 1 :=
  Refine.Aggr.only_claim_ok (drop_leaf (by decide +kernel) ev) hrep

private theorem len_u64_drop {G : ByteOracleFn} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>»
      [v] h r h' cs log) :
    ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] h r h' cs :=
  RefineG.PcsFri.dropLenU64 ev

private theorem check_extGoodG_of_len {G : ByteOracleFn}
    {kindV keyV dv da sysV vc voc : SourceValue F} {h mls mvc moc mcf mlen : Heap F}
    {csL csV csO csLen rest : List (Call F)} {lgL lgV lgO lgLen log : List V6Entry}
    {width : Nat}
    (evL : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h sysV mls csL lgL)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] mls vc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vc] mvc voc moc csO lgO)
    (hextCf : Heap.Extends moc mcf)
    (evLen : ObsFnV6 W G MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>»
      [voc] mcf (natV width) mlen csLen lgLen)
    (hwidth : width ≤ 18)
    (hbL : FieldArgsBounded csL callBound) (hbV : FieldArgsBounded csV callBound)
    (hsV : RefineG.Transcript.SampleBoundG G 64 csV) (hinfV : lgV <:+: log)
    (hrest : InnerSeg rest) :
    ExtGoodG G dv da (⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: (csL ++
      ⟨"Aggregation::aggr_verify_child", [sysV, keyV], mls⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)))) log := by
  obtain ⟨-, cK, kb, hK, hkb, hsys, hrs, hpin, hallL⟩ := load_sys_segG_closed evL hbL
  obtain ⟨-, cC, cb, hC, hcb, hbound, hlaxOk, hlaxRest, hlaxRep, hinV, hsmallImp⟩ :=
    verify_child_segG_closed evV hbV hsV hsys hrs
  have hcbSz : (⟨cb.toArray⟩ : ByteArray).size = 16 + 8 * width :=
    (Refine.Aggr.FixedClaims.observed_width (cb := ⟨cb.toArray⟩) (by simpa [ByteArray.size] using hbound)
      (by simpa using hlaxOk) (by simpa using hlaxRest) (by simpa using hlaxRep)
      (drop_leaf (by decide +kernel) evO) hextCf (len_u64_drop evLen) hwidth).2.choose_spec.2.2.2.1
  have hsmall : cb.length < 2 ^ 35 := by
    simp only [ByteArray.size, List.size_toArray] at hcbSz
    omega
  obtain ⟨cB, B, hB, hbatch, hcok, hcrep, hshort, hbok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩⟩ := hsmallImp hsmall
  have hone := only_claim_okG evO hcrep
  have hrt := encodeProof_roundtrip hsys hbok hvok hasc hshort
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  refine extGoodG_of_split (pre := ⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: csL)
    ?_ ?_ (Or.inl ?_)
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [avcName]
    · rcases hallL x hx with hl | hl
      · exact (ne_of_leaf hl).1
      · rw [hl]; decide
  · intro x hx
    have hin : InnerSeg (csV ++ ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)) :=
      hinV.append (InnerSeg.cons (by dsimp only; decide +kernel) (hinO.append hrest))
    intro he
    exact avcName_not_inner (he ▸ hin x hx)
  · refine ⟨cK, cC, cB, kb, cb, B, ?_, hkb, ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCoreG_of_steps hsys hcok hrt hvok hasc, hone, hsys, hbok,
        ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
          core_log_subset hsys hcok hrt hsub6⟩⟩, ?_⟩
    · rw [lastCall_split, List.reverse_cons]
      exact find?_append_some hK
    · rw [nextCall_split]
      exact find?_append_some hC
    · rw [nextCall_split]
      exact find?_append_some hB
    · rcases hpin with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)

private theorem cced_extGoodG {G : ByteOracleFn}
    {kindV keyV dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_child_check_env_digest"
      [kindV, keyV, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_check_env_digest».obsG rfl ob
  · subst_vars
    refine check_extGoodG_of_len (width := 10) (by assumption) (by assumption) (by assumption)
      (obsFnG_v6_heap_extends (by assumption)) (by simpa [natV] using ‹ObsFnV6 W G
        MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» _ _ _ _ _ _›)
      (by decide)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx])
      (hs.mono fun x hx => by simp [hx]) (by solve_log_infix) (by inner_segG)
  · subst_vars
    refine check_extGoodG_of_len (width := 18) (by assumption) (by assumption) (by assumption)
      (obsFnG_v6_heap_extends (by assumption)) (by simpa [natV] using ‹ObsFnV6 W G
        MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» _ _ _ _ _ _›)
      (by decide)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx])
      (hs.mono fun x hx => by simp [hx]) (by solve_log_infix) (by inner_segG)

private theorem extGoodG_append_fab {G : ByteOracleFn}
    {dV dA : SourceValue F} {l r : List (Call F)} {log : List V6Entry}
    (hb : FieldArgsBounded (l ++ r) callBound)
    (hs : RefineG.Transcript.SampleBoundG G 64 (l ++ r))
    (hl : FieldArgsBounded l callBound → RefineG.Transcript.SampleBoundG G 64 l →
      ExtGoodG G dV dA l log)
    (hr : FieldArgsBounded r callBound → RefineG.Transcript.SampleBoundG G 64 r →
      ExtGoodG G dV dA r log) :
    ExtGoodG G dV dA (l ++ r) log :=
  extGoodG_append
    (hl (hb.mono fun _ h => List.mem_append_left _ h) (hs.mono fun _ h => List.mem_append_left _ h))
    (hr (hb.mono fun _ h => List.mem_append_right _ h) (hs.mono fun _ h => List.mem_append_right _ h))

private theorem extGoodG_cons_fab {G : ByteOracleFn}
    {dV dA : SourceValue F} {n : String} {args : List (SourceValue F)} {h : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound)
    (hs : RefineG.Transcript.SampleBoundG G 64 (⟨n, args, h⟩ :: cs))
    (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → RefineG.Transcript.SampleBoundG G 64 cs →
      ExtGoodG G dV dA cs log) :
    ExtGoodG G dV dA (⟨n, args, h⟩ :: cs) log :=
  extGoodG_cons hn
    (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm)
      (hs.mono fun _ hm => List.mem_cons_of_mem _ hm))

private theorem extGoodG_of_sub {G : ByteOracleFn}
    {dV dA : SourceValue F} {cs : List (Call F)} {lg log : List V6Entry}
    (hg : ExtGoodG G dV dA cs lg) (hinf : lg <:+: log) :
    ExtGoodG G dV dA cs log :=
  extGoodG_mono_log hg hinf

local macro "ext_segG_cced" hb:ident "," hs:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hs; repeat (first
    | (intro _ _; exact extGoodG_nil _ _ _ _)
    | (intro hb' hs'; refine extGoodG_append_fab hb' hs' ?_ ?_)
    | (intro hb' hs'; refine extGoodG_cons_fab hb' hs'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hs';
        exact extGoodG_of_sub (cced_extGoodG (by assumption) hb' hs')
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact extGoodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem child_range_extGoodG {G : ByteOracleFn}
    {key dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_child_range" [key, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_range».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG_cced hb, hs, log

private theorem bridge_cert_extGoodG {G : ByteOracleFn}
    {sp bd cc dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_bridge_cert"
      [sp, bd, cc, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_bridge_cert».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG_cced hb, hs, log

local macro "ext_segG" hb:ident "," hs:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hs; repeat (first
    | (intro _ _; exact extGoodG_nil _ _ _ _)
    | (intro hb' hs'; refine extGoodG_append_fab hb' hs' ?_ ?_)
    | (intro hb' hs'; refine extGoodG_cons_fab hb' hs'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hs';
        exact extGoodG_of_sub (cced_extGoodG (by assumption) hb' hs')
          (by try subst $lg; solve_log_infix))
    | (intro hb' hs';
        exact extGoodG_of_sub (child_range_extGoodG (by assumption) hb' hs')
          (by try subst $lg; solve_log_infix))
    | (intro hb' hs';
        exact extGoodG_of_sub (bridge_cert_extGoodG (by assumption) hb' hs')
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact extGoodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem wrap_extGoodG {G : ByteOracleFn}
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_wrap" [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_wrap».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem pair_extGoodG {G : ByteOracleFn}
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem pair_structural_extGoodG {G : ByteOracleFn}
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_pair_structural"
      [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair_structural».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem discharge_binding_extGoodG {G : ByteOracleFn}
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_binding"
      [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_binding».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem cross_binding_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_cross_binding"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_cross_binding».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem catalog_join_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_catalog_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_join».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

set_option maxHeartbeats 4000000 in
private theorem discharge_eval_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_eval"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_eval».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem range_join_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_range_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_join».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem range_root_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_range_root"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_root».obsG rfl ob
  all_goals try subst cs
  all_goals ext_segG hb, hs, log

private theorem ext_extGoodG {G : ByteOracleFn}
    {dv da : SourceValue F} {dargs : List (SourceValue F)} {h0 : Heap F}
    {sidx slen vb va sys srest venv vvc voc : SourceValue F}
    {h m1 m2 m7 menv mvc moc : Heap F}
    {cs1 cs2 cs7 csE csV csO post : List (Call F)}
    {lg1 lg2 lg7 lgE lgV lgO log : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 1, sidx, slen] h vb m1 cs1 lg1)
    (evA : ObsFnV6 W G "Blake3::bytes_to_addr" [vb] m1 va m2 cs2 lg2)
    (evS : ObsFnV6 W G "SystemDeserialize::read_system" [vb] m2 (.tuple [sys, srest]) m7 cs7 lg7)
    (ld : loadValue m7 srest =
      .ok (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []))
    (evE : ObsFnV6 W G "Aggregation::aggr_assert_security_envelope" [sys] m7 venv menv csE lgE)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sys, .field 0] menv vvc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vvc] mvc voc moc csO lgO)
    (hb1 : FieldArgsBounded cs1 callBound) (hbV : FieldArgsBounded csV callBound)
    (hsV : RefineG.Transcript.SampleBoundG G 64 csV) (hinfV : lgV <:+: log)
    (hpost : ExtGoodG G dv da post log) :
    ExtGoodG G dv da (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"Blake3::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
      ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) log := by
  have ev10 := drop_leaf (by decide +kernel) ev1
  have evS0 := drop_leafBody rfl evS (readSystem_body _)
  obtain ⟨-, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded ev10 hb1
  have hs2 := Aiur.Library.Bytes.repByteStream_heapMono₂ _ (obsFnG_v6_heap_extends evA) hs
  obtain ⟨-, sysV', restV, rb, hv, hrb, himp⟩ :=
    Refine.SystemDeserialize.read_system_refines evS0.erase ⟨l, rfl, hs2⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hsys, hrs⟩ := himp rfl
  obtain ⟨-, cC, cb, hC, hcb, -, -, -, -, hinV, hsmallImp⟩ :=
    verify_child_segG_closed evV hbV hsV hsys (Refine.repSys_mono (obsFnG_v6_heap_extends evE) hrs)
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  have l1 := obs_calls_mem_of_closed leafNames_closed ev10 (by decide +kernel)
  have l2 : ∀ c ∈ cs2, c.name ∈ bytesToAddrClosedNames :=
    obsG_calls_mem_of_closed bytesToAddrClosedNames_closed evA (by decide +kernel)
  have l7 := obs_calls_mem_of_body leafNames_closed evS0 (readSystem_body _)
  have lE := obsG_calls_mem_of_body leafNames_closed evE (envelope_body _)
  let pre : List (Call F) :=
    ⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"Blake3::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE)))
  let mid : Call F := ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩
  let suf : List (Call F) := csV ++ ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post)
  have hsplit :
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"Blake3::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
        ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) =
      pre ++ mid :: suf := by
    simp [pre, mid, suf, List.append_assoc]
  rw [hsplit]
  have hlastK : lastCall (·.name == readSystemName) (pre ++ mid :: suf) pre.length =
      some ⟨"SystemDeserialize::read_system", [vb], m2⟩ := by
    rw [lastCall_split]
    have hE := find?_reverse_none (p := (·.name == readSystemName))
      fun c hc => by simpa using (ne_of_leaf (lE c hc)).2.1
    have h7 := find?_reverse_none (p := (·.name == readSystemName))
      fun c hc => by simpa using (ne_of_leaf (l7 c hc)).2.1
    simp only [pre, List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
      hE, h7]
    simp [readSystemName]
  have hnextC : nextCall readClaimsName (pre ++ mid :: suf) pre.length = some cC := by
    rw [nextCall_split]; exact find?_append_some hC
  have hlastE : lastCall (fun c => c.name == loadSysName || c.name == dynLinkName)
      (pre ++ mid :: suf) pre.length =
      some ⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ := by
    rw [lastCall_split]
    have n1 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
      fun c hc => by simpa using ⟨(ne_of_leaf (l1 c hc)).2.2.2.2.1,
        (ne_of_leaf (l1 c hc)).2.2.2.2.2⟩
    have n2 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
      fun c hc => by
        simpa using ⟨fun he => not_mem_bytesToAddrClosedNames.2.1 (he ▸ l2 c hc),
          fun he => not_mem_bytesToAddrClosedNames.2.2 (he ▸ l2 c hc)⟩
    have n7 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
      fun c hc => by simpa using ⟨(ne_of_leaf (l7 c hc)).2.2.2.2.1,
        (ne_of_leaf (l7 c hc)).2.2.2.2.2⟩
    have nE := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
      fun c hc => by simpa using ⟨(ne_of_leaf (lE c hc)).2.2.2.2.1,
        (ne_of_leaf (lE c hc)).2.2.2.2.2⟩
    simp only [pre, List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
      n1, n2, n7, nE]
    simp [loadSysName, dynLinkName]
  refine extGoodG_of_split' ?_ ?_ ?_
  · intro x hx
    simp only [pre, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | rfl | hx | rfl | hx | rfl | hx
    · simp [avcName]
    · simp [avcName]
    · exact (ne_of_leaf (l1 x hx)).1
    · simp [avcName]
    · exact fun he => not_mem_bytesToAddrClosedNames.1 (he ▸ l2 x hx)
    · simp [avcName]
    · exact (ne_of_leaf (l7 x hx)).1
    · simp [avcName]
    · exact (ne_of_leaf (lE x hx)).1
  · exact extGoodG_append (extGoodG_of_inner hinV)
      (extGoodG_cons (by simp [avcName]) (extGoodG_append (extGoodG_of_inner hinO) hpost))
  · by_cases hsmall : cb.length < 2 ^ 35
    · obtain ⟨cB, B, hB, hbatch, hcok, hcrep, hshort, hbok, hvok, hasc,
        ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩⟩ := hsmallImp hsmall
      have hone := only_claim_okG evO hcrep
      have hrt := encodeProof_roundtrip hsys hbok hvok hasc hshort
      refine Or.inl ⟨⟨"SystemDeserialize::read_system", [vb], m2⟩, cC, cB, l, cb, B,
        hlastK, by simp [streamArg, streamBytes_of_stream hs2], hnextC, hcb,
        by rw [nextCall_split]; exact find?_append_some hB, hbatch,
        ⟨verifyBatchBytesCoreG_of_steps hsys hcok hrt hvok hasc, hone, hsys, hbok,
          ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
            core_log_subset hsys hcok hrt hsub6⟩⟩,
        Or.inr (Or.inr ⟨⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩, hlastE, rfl⟩)⟩
    · exact Or.inr ⟨⟨⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩, hlastE, rfl⟩,
        ⟨"SystemDeserialize::read_system", [vb], m2⟩, cC, l, cb,
        hlastK, by simp [streamArg, streamBytes_of_stream hs2], hnextC, hcb, by omega⟩

private theorem extGoodG_of_fab_sub {G : ByteOracleFn}
    {dv da : SourceValue F} {sub cs : List (Call F)} {log : List V6Entry}
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs)
    (hsub : ∀ x ∈ sub, x ∈ cs)
    (h : FieldArgsBounded sub callBound → RefineG.Transcript.SampleBoundG G 64 sub →
      ExtGoodG G dv da sub log) :
    ExtGoodG G dv da sub log :=
  h (hb.mono hsub) (hs.mono hsub)

private theorem dynamic_link_extGoodG {G : ByteOracleFn}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ExtGoodG G dv da (⟨"Aggregation::aggr_dynamic_link", [dv, da, vi, ai, ad, od], h⟩ :: cs) log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_dynamic_link».obsG rfl ob <;>
    try subst cs
  · apply ext_extGoodG
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hs.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · try subst log; solve_log_infix
    · exact extGoodG_of_inner (by inner_segG)
  · apply ext_extGoodG
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hs.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · try subst log; solve_log_infix
    · refine extGoodG_of_fab_sub hb hs
        (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_append_right _ hx))))))))))))
        fun hpost hspost => ?_
      ext_segG hpost, hspost, log

private theorem entry_blobG_closed {G : ByteOracleFn} (E : EntryLeaves)
    {aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop vP sP : SourceValue F}
    {h m1 mh mpd m2 m3 m4 m5 mP mS : Heap F}
    {cs1 csh cspd c2 c3 c4 c5 cP cS : List (Call F)}
    {lg1 lgh lgpd lg2 lg3 lg4 lg5 lgP lgS : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 3, aidx, .field 80] h vb m1 cs1 lg1)
    (evh : ObsFnV6 W G "Blake3::hash" [vb] m1 dh mh csh lgh)
    (evp : ObsFnV6 W G "Blake3::pack_digest" [dh] mh vpd mpd cspd lgpd)
    (era1 : ObsFnV6 W G "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2 lg2)
    (eu1 : ObsFnV6 W G "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3 lg3)
    (era2 : ObsFnV6 W G "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4 lg4)
    (eu2 : ObsFnV6 W G "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5 lg5)
    (epa1 : ObsFnV6 W G "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP lgP)
    (epa2 : ObsFnV6 W G "Aggregation::aggr_pack_address" [addr2] mP sP mS cS lgS) :
    ∃ blob : List UInt8, blob.length = 80 ∧ vpd = wordsV (keyDigest blob) ∧
      vP = wordsV (allowedV blob) ∧ sP = wordsV (allowedA blob) := by
  have ev10 := drop_leaf (by decide +kernel) ev1
  have evh0 := drop_leaf (by decide +kernel) evh
  have evp0 := drop_leaf (by decide +kernel) evp
  have era10 := drop_leafBody rfl era1 (aggr_read_address_body _)
  have eu10 := drop_leaf (by decide +kernel) eu1
  have era20 := drop_leafBody rfl era2 (aggr_read_address_body _)
  have eu20 := drop_leaf (by decide +kernel) eu2
  have epa10 := drop_leafBody rfl epa1 (aggr_pack_address_body _)
  have epa20 := drop_leafBody rfl epa2 (aggr_pack_address_body _)
  obtain ⟨-, blob, hlen, hs⟩ := MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec 80
    (by decide) (by simpa using ev10.erase)
  obtain ⟨ep, rfl⟩ := pack_hash_closed hs (by omega) evh0.erase evp0.erase
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨hv1, hs1⟩ := E.read_pack_address hs' era10
    (eu10.heap_extends.trans (era20.heap_extends.trans eu20.heap_extends)) epa10
  obtain ⟨-, hs2⟩ := E.read_u64 hs1 eu10
  obtain ⟨hv2, -⟩ := E.read_pack_address hs2 era20
    (eu20.heap_extends.trans epa10.heap_extends) epa20
  refine ⟨blob, hlen, rfl, hv1, ?_⟩
  rw [hv2, List.drop_drop]
  rfl

local macro "ext_segG_entry" hb:ident "," hs:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hs; repeat (first
    | (intro _ _; exact extGoodG_nil _ _ _ _)
    | (intro hb' hs';
        exact extGoodG_of_sub
          (dynamic_link_extGoodG (by assumption)
            (hb'.mono fun _ h => List.mem_cons_of_mem _ h)
            (hs'.mono fun _ h => List.mem_cons_of_mem _ h))
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs'; refine extGoodG_append_fab hb' hs' ?_ ?_)
    | (intro hb' hs'; refine extGoodG_cons_fab hb' hs'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hs';
        exact extGoodG_of_sub (wrap_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (pair_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (pair_structural_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (discharge_binding_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (cross_binding_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (catalog_join_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (discharge_eval_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (range_join_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hs';
        exact extGoodG_of_sub (range_root_extGoodG (by assumption) hb' hs')
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro _ _; exact extGoodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

set_option maxHeartbeats 4000000 in
private theorem ix_aggr_extGoodG {G : ByteOracleFn}
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∃ blob : List UInt8, blob.length = 80 ∧ ad = wordsV (keyDigest blob) ∧
      ExtGoodG G (wordsV (allowedV blob)) (wordsV (allowedA blob)) cs log := by
  generalize hlogAmb : log = logAmb
  replace hlogAmb : log <:+: logAmb := hlogAmb ▸ List.infix_rfl
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obsG rfl ob <;> subst_vars <;>
  · obtain ⟨blob, hl, had, hv, hss⟩ := entry_blobG_closed Refine.Aggr.entryLeaves_closed
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
    subst hv hss
    exact ⟨blob, hl, had, by ext_segG_entry hb, hs, hlogAmb⟩

private theorem exists_idxOf_of_getElem? {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {j : Nat} {c : α}, xs[j]? = some c → p c = true →
      ∃ i < (xs.filter p).length, idxOf p xs i = some j
  | [], _, _, hc, _ => by simp at hc
  | x :: xs, 0, c, hc, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact ⟨0, by simp [hp], by simp [idxOf, hp]⟩
  | x :: xs, j + 1, c, hc, hp => by
    simp only [List.getElem?_cons_succ] at hc
    obtain ⟨i, hi, hidx⟩ := exists_idxOf_of_getElem? p xs hc hp
    by_cases hx : p x = true
    · exact ⟨i + 1, by simp [hx]; omega, by simp [idxOf, hx, hidx]⟩
    · exact ⟨i, by simp [hx, hi], by simp [idxOf, hx, hidx]⟩

private theorem checkOkG_of_extCheckOkG {G : ByteOracleFn} {dV dA : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry} {i j : Nat}
    (hidx : checkIdx cs i = some j)
    (hok : ExtCheckOkG G dV dA cs log j)
    (hsmall : ExternalCheck cs i → (childDec aggrRepIface cs i).2.1.size < 2 ^ 35) :
    CheckOkG aggrRepIface G dV dA cs log j := by
  rcases hok with hok | ⟨⟨cE, hE, hEn⟩, cK, cC, kb, cb, h1, h2, h3, h4, hge⟩
  · exact hok
  · have hlt := hsmall ⟨j, cE, hidx, hE, hEn⟩
    simp only [childDec, hidx, childAt, h1, h2, h3, h4, Option.bind_some, Option.getD_some,
      ByteArray.size, List.size_toArray] at hlt
    omega

/-- **Callback-free `IxAggrGoodGOn` for `aggrRepIface`** under `SampleBoundG G 64 cs` and
`ExtClaimsSmall cs` (bounding Shape-17 external claim streams below `2 ^ 35` bytes), suitable for
direct composition with `RefineG.AggrSlice.ix_aggr_children_acceptedG_on` and
`RefineG.AggrSlice.ix_aggr_children_weakAcceptedG_on`. -/
theorem ix_aggr_goodG_on_extSmall (G : ByteOracleFn) :
    IxAggrGoodGOn aggrRepIface G
      (fun cs _ => RefineG.Transcript.SampleBoundG G 64 cs ∧ ExtClaimsSmall cs) := by
  intro ad od r h cs log ob hb ⟨hs, hext⟩
  obtain ⟨blob, hlen, had, hgood⟩ := ix_aggr_extGoodG ob hb hs
  refine ⟨blob, hlen, had, fun j c hc hn => ?_⟩
  obtain ⟨i, hi, hidx⟩ := exists_idxOf_of_getElem? (fun c : Call F => c.name == avcName) cs hc
    (by simpa using hn)
  exact checkOkG_of_extCheckOkG hidx (hgood j c hc hn) (hext i hi)

/-- **Callback-free child acceptance of `MultiStark::ix_aggr` under `ObsFnV6 W G`** with no
`ExtClaimsSmall` hypothesis. Every pinned child (shapes 0–16, 18, and Shape 17's `SomeBridge`
bridge-certificate child) is unconditionally accepted by `aggrVerifyChildBytesG G kind` with a
child sub-log `childLog <:+: log` covering all oracle queries; Shape 17's external child is
guarded solely by `n.2.1.size < 2 ^ 35`. -/
theorem ix_aggr_children_acceptedG_closed {G : ByteOracleFn}
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∃ blob : List UInt8, blob.length = 80 ∧ ad = wordsV (keyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec aggrRepIface cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((∃ kind : Nat,
              aggrVerifyChildBytesG G kind (allowedV blob) (allowedA blob)
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1 ∧
              (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind (allowedV blob) (allowedA blob)
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
              (∀ kind' dV dA,
                ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind' dV dA
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
              (∀ kind' dV dA,
                ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind' dV dA
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log)) ∨
            (ExternalCheck cs i ∧
              (n.2.1.size < 2 ^ 35 →
                CoreAcceptedG G n ∧
                (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
                (∀ kind dV dA,
                  ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                      (CompressWrapSpec.ofUInt8List n.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
                (∀ kind dV dA,
                  ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                      (CompressWrapSpec.ofUInt8List n.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log)))) := by
  obtain ⟨blob, hlen, had, hgood⟩ := ix_aggr_extGoodG ob hb hs
  refine ⟨blob, hlen, had, fun i hi => ?_⟩
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  rcases hgood j c hc (by simpa using hn) with hok | ⟨⟨cE, hE, hEn⟩, cK, cC, kb, cb, h1, h2, h3, h4, hge⟩
  · obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6,
      ⟨hcore, -, -, -, sysV, bv, r', h', cs', childLog, -, -, -, -, -, hli, -, hsubC⟩, hpin⟩ := hok
    have hdec : childDec aggrRepIface cs i =
        (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(aggrRepIface.encodeProof (pinOf kb) B).toArray⟩) := by
      simp only [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6, Option.bind_some,
        Option.map_some, Option.getD_some]
    dsimp only
    rw [hdec]
    have hcore' : verifyBatchBytesCoreG G 1 (CompressWrapSpec.ofUInt8List kb)
        (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B)) = 1 := by
      simpa only [ofUInt8List_eq_ofBytes] using hcore
    have hlogC' : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (CompressWrapSpec.ofUInt8List kb)
        (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ childLog := by
      simpa only [ofUInt8List_eq_ofBytes] using hsubC
    have hallChild : ∀ kind dV dA,
        ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List kb)
          (CompressWrapSpec.ofUInt8List cb)
          (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ childLog :=
      fun kind dV dA _ he => hlogC' _ (aggrVerifyChildBytesGWithLog_snd_subset kind dV dA _ _ _ he)
    have hallParent : ∀ kind dV dA,
        ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List kb)
          (CompressWrapSpec.ofUInt8List cb)
          (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ log :=
      fun kind dV dA _ he => hli.subset (hallChild kind dV dA _ he)
    refine ⟨childLog, hli, ?_⟩
    rcases hpin with hV | hA | ⟨cE, hE, hEn⟩
    · refine Or.inl ⟨0, ?_, hallChild 0 _ _, hallChild, hallParent⟩
      have heq := proj8_wordsV (keyDigest_canon kb) (addrWords_canon _) hV
      simp only [aggrVerifyChildBytesG, ↓reduceIte, beq_self_eq_true]
      rw [ofUInt8List_eq_ofBytes,
        show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = allowedV blob from heq,
        digestWordsEqNat_self]
      simpa [ofUInt8List_eq_ofBytes] using hcore'
    · refine Or.inl ⟨1, ?_, hallChild 1 _ _, hallChild, hallParent⟩
      have heq := proj8_wordsV (keyDigest_canon kb) (addrWords_canon _) hA
      simp only [aggrVerifyChildBytesG]
      rw [ofUInt8List_eq_ofBytes,
        show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = allowedA blob from heq]
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, digestWordsEqNat_self]
      simpa [ofUInt8List_eq_ofBytes] using hcore'
    · exact Or.inr ⟨⟨j, cE, hidx, hE, hEn⟩, fun _ =>
        ⟨by simpa [CoreAcceptedG] using hcore', hlogC', hallChild, hallParent⟩⟩
  · refine ⟨[], List.nil_infix, Or.inr ⟨⟨j, cE, hidx, hE, hEn⟩, fun hlt => ?_⟩⟩
    simp only [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, Option.bind_some, Option.getD_some,
      ByteArray.size, List.size_toArray] at hlt
    omega

/-- Drop-in corollary of `ix_aggr_goodG_on_extSmall` matching
`RefineG.AggrSlice.ix_aggr_children_acceptedG_on`. -/
theorem ix_aggr_children_acceptedG_of_extSmall {G : ByteOracleFn}
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs)
    (hext : ExtClaimsSmall cs) :
    ∃ blob : List UInt8, blob.length = 80 ∧ ad = wordsV (keyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec aggrRepIface cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((∃ kind : Nat,
              aggrVerifyChildBytesG G kind (allowedV blob) (allowedA blob)
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1 ∧
              (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind (allowedV blob) (allowedA blob)
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) :=
  RefineG.AggrSlice.ix_aggr_children_acceptedG_on (ix_aggr_goodG_on_extSmall G) ob hb ⟨hs, hext⟩

/-- **Oracle-gate child acceptance of `MultiStark::ix_aggr`**, lifting a hint-consistent execution
of `toOracleGateWorld MultiStarkSource.Aggregate.source` directly through
`obsFnWithHints_oracleGateWorld_to_obsFnG_v6` into `ix_aggr_children_acceptedG_closed`. -/
theorem ix_aggr_children_acceptedG_of_oracleGate {G : ByteOracleFn}
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source) (OracleHintRel G)
      "MultiStark::ix_aggr" [ad, od] [] r h cs)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∃ (cs' : List (Call F)) (log : List V6Entry) (blob : List UInt8),
      cs'.Sublist cs ∧
      ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs' log ∧
      blob.length = 80 ∧ ad = wordsV (keyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs').length,
        let n := childDec aggrRepIface cs' i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((∃ kind : Nat,
              aggrVerifyChildBytesG G kind (allowedV blob) (allowedA blob)
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1 ∧
              (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind (allowedV blob) (allowedA blob)
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
              (∀ kind' dV dA,
                ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind' dV dA
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
              (∀ kind' dV dA,
                ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind' dV dA
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log)) ∨
            (ExternalCheck cs' i ∧
              (n.2.1.size < 2 ^ 35 →
                CoreAcceptedG G n ∧
                (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                    (CompressWrapSpec.ofUInt8List n.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
                (∀ kind dV dA,
                  ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                      (CompressWrapSpec.ofUInt8List n.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
                (∀ kind dV dA,
                  ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                      (CompressWrapSpec.ofUInt8List n.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                      (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log)))) := by
  obtain ⟨cs', log, hsub, ob'⟩ :=
    obsFnWithHints_oracleGateWorld_to_obsFnG_v6 aggregate_hasV6OracleGates ob
  obtain ⟨blob, hlen, had, hchildren⟩ :=
    ix_aggr_children_acceptedG_closed ob' (hb.mono hsub.subset) (hs.mono hsub.subset)
  exact ⟨cs', log, blob, hsub, ob', hlen, had, hchildren⟩

private theorem aggrChildG_self_of_core {G : ByteOracleFn} {kb cb pb : List UInt8}
    (hcore : verifyBatchBytesCoreG G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes pb) = 1) :
    aggrVerifyChildBytesG G 0 (keyDigest kb) (keyDigest kb)
      (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
      (CompressWrapSpec.ofUInt8List pb) = 1 := by
  simp only [aggrVerifyChildBytesG, beq_self_eq_true, ↓reduceIte, ofUInt8List_eq_ofBytes]
  rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = keyDigest kb from rfl,
    digestWordsEqNat_self]
  simpa using hcore

/-- **Callback-free weak pinned acceptance of every decoded child** (taking `WeakLeafG` and
`ChildWeakBridgeG G`, with no `ExtClaimsSmall` hypothesis). For every pinned child, the
`ExternalCheck cs i → c.2.1.size < 2 ^ 35` guard is vacuous; Shape 17's external child requires
`c.2.1.size < 2 ^ 35`. -/
theorem ix_aggr_children_weakAcceptedG_closed {G : ByteOracleFn}
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG aggrRepIface G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec aggrRepIface cs i
      (ExternalCheck cs i → c.2.1.size < 2 ^ 35) →
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨blob, -, -, hgood⟩ := ix_aggr_extGoodG ob hb hs
  intro i hi
  dsimp only
  intro hsmall
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6,
    ⟨hcore, hone, hsys, hbok, sysV, bv, r', h', cs', log', hargs, hrs, hrb, hvb, hvbb, hli, -,
      hsubC⟩, -⟩ := checkOkG_of_extCheckOkG hidx (hgood j c hc (by simpa using hn)) hsmall
  have hdec : childDec aggrRepIface cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(aggrRepIface.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6, Option.bind_some,
      Option.map_some, Option.getD_some]
  rw [hdec]
  have hlogChild : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ log' := by
    intro kind dV dA e he
    have heC := aggrVerifyChildBytesGWithLog_snd_subset kind dV dA _ _ _ he
    simp only [ofUInt8List_eq_ofBytes] at heC
    exact hsubC e heC
  have hlogParent : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ log :=
    fun kind dV dA e he => hli.subset (hlogChild kind dV dA e he)
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    log', hli, hlogChild, hlogParent,
    fun kind dV dA => obsFnG_v6_callsLogged_of_subset ob (hlogParent kind dV dA),
    fun k hk hkey hunseg hwt hbounds hclaim => ?_⟩
  rw [hargs] at hvb
  have hrest := W'.verify_batch_rest hvb hvbb hsys hrs hbok hrb k hk hkey
  exact hChildWeak (dV := keyDigest kb) (dA := keyDigest kb)
    ⟨0, aggrChildG_self_of_core hcore⟩ (by simpa using hone) rfl
    hk hkey hunseg hwt hbounds (by simpa using hclaim) hrest

/-- **Callback-free weak pinned acceptance without `WeakLeafG`**, discharging `restDerivedBQG`
from `c.1.size < 2 ^ 40` and `c.2.2.size < 2 ^ 40` via
`Oracle.CallsLog.restDerivedBQG_weak_of_aggrChildG`. -/
theorem ix_aggr_children_weakAcceptedG_of_sizeLt {G : ByteOracleFn}
    (hChildWeak : ChildWeakBridgeG G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec aggrRepIface cs i
      (ExternalCheck cs i → c.2.1.size < 2 ^ 35) →
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨blob, -, -, hgood⟩ := ix_aggr_extGoodG ob hb hs
  intro i hi
  dsimp only
  intro hsmall
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6,
    ⟨hcore, hone, -, -, _, _, _, _, _, log', -, -, -, -, -, hli, -, hsubC⟩, -⟩ :=
    checkOkG_of_extCheckOkG hidx (hgood j c hc (by simpa using hn)) hsmall
  have hdec : childDec aggrRepIface cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(aggrRepIface.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6, Option.bind_some,
      Option.map_some, Option.getD_some]
  rw [hdec]
  have hlogChild : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ log' := by
    intro kind dV dA e he
    have heC := aggrVerifyChildBytesGWithLog_snd_subset kind dV dA _ _ _ he
    simp only [ofUInt8List_eq_ofBytes] at heC
    exact hsubC e heC
  have hlogParent : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (aggrRepIface.encodeProof (pinOf kb) B))).2, e ∈ log :=
    fun kind dV dA e he => hli.subset (hlogChild kind dV dA e he)
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    log', hli, hlogChild, hlogParent,
    fun kind dV dA => obsFnG_v6_callsLogged_of_subset ob (hlogParent kind dV dA),
    fun k hk hkey hunseg hwt hbounds hclaim hkb hpb => ?_⟩
  have haggr := aggrChildG_self_of_core hcore
  have haggr' : aggrVerifyChildBytesG G 0 (keyDigest kb) (keyDigest kb)
      (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes (aggrRepIface.encodeProof (pinOf kb) B)) = 1 := by
    simpa only [ofUInt8List_eq_ofBytes] using haggr
  have hrest := Oracle.CallsLog.restDerivedBQG_weak_of_aggrChildG G (kind := 0)
    (ixvmVkDigest := keyDigest kb) (selfVkDigest := keyDigest kb) (cb := ⟨cb.toArray⟩)
    hk hkey hbounds (by simpa using haggr') hkb hpb
  exact hChildWeak (dV := keyDigest kb) (dA := keyDigest kb)
    ⟨0, haggr⟩ (by simpa using hone) rfl
    hk hkey hunseg hwt hbounds (by simpa using hclaim) hrest

/-- Drop-in corollary of `ix_aggr_goodG_on_extSmall` matching
`RefineG.AggrSlice.ix_aggr_children_weakAcceptedG_on`. -/
theorem ix_aggr_children_weakAcceptedG_of_extSmall {G : ByteOracleFn}
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG aggrRepIface G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs)
    (hext : ExtClaimsSmall cs) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec aggrRepIface cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  RefineG.AggrSlice.ix_aggr_children_weakAcceptedG_on (ix_aggr_goodG_on_extSmall G) hChildWeak W'
    ob hb ⟨hs, hext⟩

/-- `ExtClaimsSmall` wrapper around `ix_aggr_children_weakAcceptedG_of_sizeLt` (no `WeakLeafG`). -/
theorem ix_aggr_children_weakAcceptedG_of_extSmall_sizeLt {G : ByteOracleFn}
    (hChildWeak : ChildWeakBridgeG G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hs : RefineG.Transcript.SampleBoundG G 64 cs)
    (hext : ExtClaimsSmall cs) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec aggrRepIface cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  fun i hi => ix_aggr_children_weakAcceptedG_of_sizeLt hChildWeak ob hb hs i hi (hext i hi)

/-! ## Section 5: Axiom Audits -/

/-- info: 'RefineG.Combine.svCalleesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms svCalleesG

/-- info: 'RefineG.Combine.verify_batch_closedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_closedGF

/-- info: 'RefineG.Combine.verify_child_observedGF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_observedGF_closed

/-- info: 'RefineG.Combine.ix_aggr_children_acceptedG_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_acceptedG_closed

/-- info: 'RefineG.Combine.ix_aggr_children_acceptedG_of_oracleGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_acceptedG_of_oracleGate

end RefineG.Combine

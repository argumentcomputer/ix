import IxCCAiur.Compression.WireBridge.PcsBridgeMulti
import IxCCAiur.Compression.WireBridge.RosAgreeMulti
import IxCCAiur.Compression.WireBridge.PcsCommitsMulti
import IxCCAiur.Compression.WireBridge.MirrorClosed

/-! # `PcsRunMulti` from the mirror's PCS check (`WireBridge.PcsRunMulti`)

Generalizes `WireBridge.PcsRun` (and the weight-conditioned agreement composition of
`WireBridge.TensorWeights`, `WireBridge.PcsCommitsAgree`, and `WireBridge.MirrorClosed`) from binary
folding to the canonical multi-arity schedule `scheduleOfShape params (claimShape claims)` and
arbitrary `logFinalPolyLen`:

* **Agreeing challenges and weights** (`pcsChallengesMulti_weightsAgree`, `PcsQueriesAgreeMulti`,
  `PcsCommitsAgreeMulti`, `PcsCommitsAgreeMultiW`, `pcsQueriesAgreeMultiW_of`,
  `pcsCommitsAgreeMultiW_of`): reuses `ChalAgree`, `WeightsAgree`, `PcsInputAgree`, and
  `PcsQueriesAgreeMultiW`, and defines the matching multi-arity query and commit-phase agreement
  predicates.
* **Commit-phase agreement from reduced openings** (`pcsCommitsAgreeMultiW_of_rosAgree`,
  `pcsCommitsAgreeMultiW_of_pinned`): instantiates `commitChecksMulti_of_claims` at
  `pcsLevelsMulti` from `MirrorRosAgreeMulti` (and `mirrorRosAgreeMulti_of_pinnedWith`).
* **`PcsRunMulti` from an accepted `PcsArgs` run** (`pcsRunMulti_of_agree`,
  `pcsRunMulti_of_agreeW`, `pcsRunMulti_of_rosAgree`, `pcsRunMulti_of_pinned`,
  `verifyClaimsFromTensorMultiArity_of_pinned`): combines `pcsChallengesMulti_agree_of_schedule`
  (or `pcsChallengesMulti_agree` with the tighter `pcsBufferOkMulti` bound) with the three
  agreement predicates, keeping every statement parametric in `canonicalScheduleOk = true`.
* **One shard from the mirror** (`verifyClaimsFromTensorMultiArity_of_mirror_multi`,
  `pcs_of_mirror_multiW`, `pcs_of_mirror_multi`, `pcsRunMulti_of_shard_pinned`,
  `verifyClaimsFromTensorMultiArity_of_mirror_pinned`, `pcs_of_mirror_pinned_multi`): lifts the
  `PcsArgs` lemmas to a shard accepted by `verifyShardWithFloor 1`, covering all
  `1 ≤ maxLogArity ≤ 3` uniformly and discharging `PcsInputAgree`, `PcsQueriesAgreeMultiW`, and
  `PcsCommitsAgreeMultiW` at `openingClaimsPinned` via `pcsInputAgree_of_checks`,
  `pcsQueriesAgreeMultiW_of_pinned`, `pcsCommitsAgreeMultiW_of_pinned`,
  `stage1ClaimsRel_of_pinnedWith`, and `fixedClaimsRel_of_pinnedWith`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Agreeing multi-arity queries and commitments -/

/-- **The challenges of CertiFRI's multi-arity PCS run agree on the tensor weights.** -/
theorem pcsChallengesMulti_weightsAgree (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    WeightsAgree params claims (pcsChallengesMulti s params claims arities proof) :=
  ⟨rfl, rfl⟩

/-- **The multi-arity queries at the mirror's challenges**: at any CertiFRI challenges agreeing
with the mirror's, every query passes `checkQueryTensorMulti` along `arities`. -/
def PcsQueriesAgreeMulti (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch →
    (pcsResultsMulti params claims arities proof ch).all (·.ok) = true

/-- **The multi-arity commit-phase commitments at the mirror's challenges**: at any CertiFRI
challenges agreeing with the mirror's, the rows of CertiFRI's multi-arity fold chains open against
the commit-phase commitments (`commitChecksMulti` with `v6FriMmcs`). -/
def PcsCommitsAgreeMulti (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch →
    commitChecksMulti v6FriMmcs params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows)) = true

/-- **The multi-arity commit-phase commitments at the mirror's challenges**, restricted to CertiFRI
challenges whose schedule weights satisfy `WeightsAgree` (matching `PcsQueriesAgreeMultiW`). -/
def PcsCommitsAgreeMultiW (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch → WeightsAgree params claims ch →
    commitChecksMulti v6FriMmcs params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows)) = true

/-- Unconditional `PcsQueriesAgreeMulti` implies weight-conditioned `PcsQueriesAgreeMultiW`. -/
theorem pcsQueriesAgreeMultiW_of {a : PcsArgs} {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof}
    (h : PcsQueriesAgreeMulti a params claims arities proof) :
    PcsQueriesAgreeMultiW a params claims arities proof :=
  fun ch hag _ => h ch hag

/-- Unconditional `PcsCommitsAgreeMulti` implies weight-conditioned `PcsCommitsAgreeMultiW`. -/
theorem pcsCommitsAgreeMultiW_of {a : PcsArgs} {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof}
    (h : PcsCommitsAgreeMulti a params claims arities proof) :
    PcsCommitsAgreeMultiW a params claims arities proof :=
  fun ch hag _ => h ch hag

/-- **`PcsCommitsAgreeMultiW` from an accepted mirror PCS check and `MirrorRosAgreeMulti`**,
instantiating `commitChecksMulti_of_claims` at `pcsLevelsMulti`. -/
theorem pcsCommitsAgreeMultiW_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hros : MirrorRosAgreeMulti a params claims arities proof) :
    PcsCommitsAgreeMultiW a params claims arities proof := by
  intro ch hag hw
  exact commitChecksMulti_of_claims (levels := pcsLevelsMulti params claims arities)
    hacc hF hn hnq har hag fun boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb => by
      obtain ⟨h0, hroll, -⟩ := hros ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest
        hrb
      exact ⟨h0, hroll⟩

/-- **`PcsCommitsAgreeMultiW` at CertiFRI's pinned opening claims**, combining
`pcsCommitsAgreeMultiW_of_rosAgree` and `mirrorRosAgreeMulti_of_pinnedWith`. -/
theorem pcsCommitsAgreeMultiW_of_pinned {a : PcsArgs} (hacc : a.Accepts) {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hF : FriRel a.opening P.openingProof)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hpin : a.pinning = 1)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsCommitsAgreeMultiW a params (openingClaimsPinned sys P ζ z0 pins) arities P.openingProof :=
  pcsCommitsAgreeMultiW_of_rosAgree hacc hF hn hnq har
    (mirrorRosAgreeMulti_of_pinnedWith hacc hpin hlb hnq har hn hsd hlay hz hz0 hsh hfixed hpins
      hLD hS2 hQ hF hS1 hFix)

/-! ## `PcsRunMulti` from `PcsArgs` -/

/-- **`PcsRunMulti` from an accepted mirror PCS check**, combining
`pcsChallengesMulti_agree_of_schedule` with `PcsInputAgree`, `PcsQueriesAgreeMulti`, and
`PcsCommitsAgreeMulti` along `scheduleOfShape params (claimShape claims)`. -/
theorem pcsRunMulti_of_agree {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true)
    (hin : PcsInputAgree a params claims proof)
    (hq : PcsQueriesAgreeMulti a params claims (scheduleOfShape params (claimShape claims)) proof)
    (hcm : PcsCommitsAgreeMulti a params claims (scheduleOfShape params (claimShape claims)) proof) :
    PcsRunMulti s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hv : scheduleValid params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) = true :=
    har ▸ scheduleValid_of_pcsFriVerify hacc hnq0 hlb hfp hma hsd
  obtain ⟨hpow, hag⟩ := pcsChallengesMulti_agree_of_schedule hacc hrel hF har hv hlb hfp hnq hcb
    hqb hcb32 hqb32 htc hlay hwb hbuf
  exact ⟨hpow, hin _ hag, hq _ hag, hcm _ hag⟩

/-- **`PcsRunMulti` from an accepted mirror PCS check**, with weight-conditioned query and
commit-phase agreement (`PcsQueriesAgreeMultiW`, `PcsCommitsAgreeMultiW`) and the schedule-length
buffer check `pcsBufferOkMulti`. -/
theorem pcsRunMulti_of_agreeW {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims (scheduleOfShape params (claimShape claims)) proof = true)
    (hin : PcsInputAgree a params claims proof)
    (hq : PcsQueriesAgreeMultiW a params claims (scheduleOfShape params (claimShape claims)) proof)
    (hcm : PcsCommitsAgreeMultiW a params claims (scheduleOfShape params (claimShape claims))
      proof) :
    PcsRunMulti s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hv : scheduleValid params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) = true :=
    har ▸ scheduleValid_of_pcsFriVerify hacc hnq0 hlb hfp hma hsd
  have hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax :=
    a.logMaxHeight_eq_logGmax_of_scheduleValid har hlb hfp hv
  obtain ⟨hpow, hag⟩ := pcsChallengesMulti_agree hacc hrel hF har hn hnq hcb hqb hcb32 hqb32 htc
    hlay hwb hbuf
  have hw := pcsChallengesMulti_weightsAgree s params claims
    (scheduleOfShape params (claimShape claims)) proof
  exact ⟨hpow, hin _ hag, hq _ hag hw, hcm _ hag hw⟩

/-- **`PcsRunMulti` from an accepted mirror PCS check and `MirrorRosAgreeMulti`**, discharging
both queries (`pcsQueriesAgreeMultiW_of_rosAgree`) and commit-phase commitments
(`pcsCommitsAgreeMultiW_of_rosAgree`). -/
theorem pcsRunMulti_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims (scheduleOfShape params (claimShape claims)) proof = true)
    (hin : PcsInputAgree a params claims proof)
    (hros : MirrorRosAgreeMulti a params claims (scheduleOfShape params (claimShape claims))
      proof) :
    PcsRunMulti s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax := by
    rw [hlb]
    exact logMaxHeight_eq_proofLogGmax hsd (treeDepthOkMulti_of_pcsFriVerify hacc hnq0)
  exact pcsRunMulti_of_agreeW hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd htc
    hlay hwb hbuf hin
    (pcsQueriesAgreeMultiW_of_rosAgree hacc hF hlb hfp hnq har hn hin hros)
    (pcsCommitsAgreeMultiW_of_rosAgree hacc hF hn hnq har hros)

/-- **`PcsRunMulti` at CertiFRI's pinned opening claims**, discharging `PcsInputAgree`,
`PcsQueriesAgreeMultiW`, and `PcsCommitsAgreeMultiW` via `pcsInputAgree_of_checks`,
`pcsQueriesAgreeMultiW_of_pinned`, and `pcsCommitsAgreeMultiW_of_pinned`. -/
theorem pcsRunMulti_of_pinned {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (htc : tensorCapOk params (claimShape (openingClaimsPinned sys P ζ z0 pins)) = true)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s (openingClaimsPinned sys P ζ z0 pins)
      (scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins))) P.openingProof
      = true)
    (hinl : inputLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk a.opening = true) (hpin : a.pinning = 1)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsRunMulti s params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins)) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb]
    exact logMaxHeight_eq_proofLogGmax hsd (treeDepthOkMulti_of_pcsFriVerify hacc hnq0)
  have hin := pcsInputAgree_of_checks hacc hF hnq hinl hbytes
  exact pcsRunMulti_of_agreeW hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd htc
    hlay hwb hbuf hin
    (pcsQueriesAgreeMultiW_of_pinned hacc hF hlb hfp hnq har hn hsd hin hpin hlay hz hz0 hsh hfixed
      hpins hLD hS2 hQ hS1 hFix)
    (pcsCommitsAgreeMultiW_of_pinned hacc hF hlb hnq har hn hsd hpin hlay hz hz0 hsh hfixed hpins
      hLD hS2 hQ hS1 hFix)

/-- **`verifyClaimsFromTensorMultiArity` at CertiFRI's pinned opening claims directly from an
accepted `PcsArgs` run.** -/
theorem verifyClaimsFromTensorMultiArity_of_pinned {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hcl : claimsShapeOk params P.logDegrees (openingClaimsPinned sys P ζ z0 pins) P.openingProof
      = true)
    (htc : tensorCapOk params (claimShape (openingClaimsPinned sys P ζ z0 pins)) = true)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s (openingClaimsPinned sys P ζ z0 pins)
      (scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins))) P.openingProof
      = true)
    (hinl : inputLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk a.opening = true) (hpin : a.pinning = 1)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s params
      (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true :=
  verifyClaimsFromTensorMultiArity_of_pcsArgs hacc hnq0 hma1 hc hF hlb hfp hma hnq hLD hcl
    (pcsRunMulti_of_pinned hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32
      (shapeDegrees_of_claimsShapeOk_of_eq hLD hcl) htc hlay hwb hbuf hinl hbytes hpin hz hz0 hsh
      hfixed hpins hLD hS2 hQ hS1 hFix)

/-! ## One shard -/

/-- **`verifyClaimsFromTensorMultiArity` for one shard from the mirror**, given weight-conditioned
agreement (`PcsQueriesAgreeMultiW`, `PcsCommitsAgreeMultiW`) and `pcsBufferOkMulti`. -/
theorem verifyClaimsFromTensorMultiArity_of_mirror_multi {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof = true)
    (hin : PcsInputAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiW (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiW (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).state
      sys.fri claims P.openingProof = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok
    = 1 from hok)
  have hacc : (shardPcsArgs m p input shard z0m pins).Accepts := hsa.pcs_accepted.raw_accepted
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := shardFiatShamir_bridge hch hsh hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hbuf hsa.fs_ok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  have hcb : sys.fri.commitPowBits = m.params.commitPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.1]; rfl
  have hqb : sys.fri.queryPowBits = m.params.queryPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.2.1]; rfl
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hrun := pcsRunMulti_of_agreeW hacc hrelZ hP.2.2.2.2.2.2.1 hsa.securityFloor.numQueries_pos hc
    hlb hlfp hmla hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd htc
    hlay hwb hpb hin hq hcm
  exact verifyClaimsFromTensorMultiArity_of_mirror hrel hs hok hP hc hcl hrun

/-- **The PCS check of one shard from the mirror (weight-conditioned, uniform over
`1 ≤ maxLogArity ≤ 3`)**, closing the `(aiurProfile k).multiArity` branch at the state after
`mainChallenges`. -/
theorem pcs_of_mirror_multiW {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof = true)
    (hin : PcsInputAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiW (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiW (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof) = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok
    = 1 from hok)
  exact verifyClaimsFromTensor_dispatch_of_multiArity hrel hs hsa.maxLogArity_bounds.1
    (verifyClaimsFromTensorMultiArity_of_mirror_multi hrel hs hok hP hch hsh hbuf hc htc hcl hlay
      hwb hpb hin hq hcm)

/-- **The PCS check of one shard from the mirror**, multi-arity counterpart of `pcs_of_mirror`,
covering all `1 ≤ maxLogArity ≤ 3` uniformly (in particular the `multiArity = true` branch for
`1 < maxLogArity ≤ 3` and the binary branch via `verifyClaimsFromTensor_eq_multiArity` for
`maxLogArity = 1`). -/
theorem pcs_of_mirror_multi {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state sys.fri claims P.openingProof
      = true)
    (hin : PcsInputAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMulti (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMulti (shardPcsArgs m p input shard z0m pins) sys.fri claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof) = true :=
  pcs_of_mirror_multiW hrel hs hok hP hch hsh hbuf hc htc hcl hlay hwb
    (pcsBufferOkMulti_of_scheduleOfShape hpb) hin (pcsQueriesAgreeMultiW_of hq)
    (pcsCommitsAgreeMultiW_of hcm)

/-- **`PcsRunMulti` for one shard at CertiFRI's pinned opening claims**, discharging input, query,
and commit-phase agreement from the shard's runnable checks and key relations. -/
theorem pcsRunMulti_of_shard_pinned {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    PcsRunMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state sys.fri
      (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins) P.openingProof := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pinsM).ok
    = 1 from hok)
  have hacc : (shardPcsArgs m p input shard z0m pinsM).Accepts := hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hz, ⟨o, hrelZ⟩⟩ := shardFiatShamir_bridge hch hsh hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hbuf hsa.fs_ok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  have hcb : sys.fri.commitPowBits = m.params.commitPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.1]; rfl
  have hqb : sys.fri.queryPowBits = m.params.queryPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.2.1]; rfl
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 := stage1ClaimsRel_of_pinnedWith hrel hchk hs hP hshape hsc hsp hpr hpins hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0
  refine pcsRunMulti_of_pinned hacc hrelZ hP.2.2.2.2.2.2.1 hsa.securityFloor.numQueries_pos hc
    hlb hlfp hmla hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le
    (shapeDegrees_of_claimsShapeOk hP hcl) htc hlay hwb hpb hinl hbytes hp1 hz hz0 hshape hfixed
    hpins (lrel_eq hP.2.2.2.2.2.1) hP.2.2.2.2.2.2.2.2.2.2 hP.2.2.2.2.2.2.2.1 ?_ ?_
  · show Stage1ClaimsRel (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins
    rw [hp1]
    exact hS1
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices _ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix

/-- **`verifyClaimsFromTensorMultiArity` for one shard at CertiFRI's pinned opening claims**,
discharging `PcsInputAgree`, `PcsQueriesAgreeMultiW`, and `PcsCommitsAgreeMultiW`. -/
theorem verifyClaimsFromTensorMultiArity_of_mirror_pinned {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).state
      sys.fri (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins) P.openingProof
      = true :=
  verifyClaimsFromTensorMultiArity_of_mirror hrel hs hok hP hc hcl
    (pcsRunMulti_of_shard_pinned hrel hchk hs hrank hfixed hp1 hok hP hch hsh hbuf hz0 hpr hshape
      hpins hfa hc htc hcl hlay hwb hpb hinl hbytes)

/-- **Unified pinned shard PCS check from the mirror (uniform over `1 ≤ maxLogArity ≤ 3`)**,
discharging `PcsInputAgree`, `PcsQueriesAgreeMultiW`, and `PcsCommitsAgreeMultiW` at
`openingClaimsPinned` and remaining parametric in `canonicalScheduleOk = true`. -/
theorem pcs_of_mirror_pinned_multi {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
              (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins) P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
              (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pins) P.openingProof)
      = true :=
  pcs_of_checks_multi hrel hs hok hP hc hcl
    (pcsRunMulti_of_shard_pinned hrel hchk hs hrank hfixed hp1 hok hP hch hsh hbuf hz0 hpr hshape
      hpins hfa hc htc hcl hlay hwb hpb hinl hbytes)

end WireBridge

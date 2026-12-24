import IxCCAiur.Compression.Refine.Pcs.OpenRep

/-! # The mirror's view of the deployed PCS entry (`Refine.Pcs.OpenSide`)

`Pcs::pcs_fri_verify` takes the stage-1 round and the preprocessed round as the shard proof
holds them, with the claimed values at `z₀` (`main_pins`, `fixed_pins`) separately, and appends
those as third rows itself under stage-1 pinning (`append_pin_rows`). The mirror's
`CompressWrapPure.pcsFriVerify` receives the rounds with the pins already appended
(`pinnedOpenings`). `pinStage1` and `pinPrep` are the rounds the mirror receives.

The deployed challenger never gives up: `Transcript::ch_sample_field` rejects words `≥ p`
without bound, while the mirror's `chSampleGl` gives up after 64 consecutive rejections
(`ok = 0`); and the keyed BLAKE3 contract of the transcript hash covers inputs below `2^64`
bytes. `PcsSamplesOk` collects, for one run of the mirror's `pcsFriVerify`, exactly these two
properties at every challenger state the run samples from: every extension sample succeeds and
every hashed input is below `2^64` bytes. It is a property of the mirror's values alone. -/

set_option autoImplicit false

namespace Refine.Pcs

open StarkWire CompressWrapPure

/-! ## The rounds the mirror opens -/

/-- The stage-1 round the PCS opens: under pinning (`pinning = 1`) each matrix with its values
at `z₀` appended as a third row. -/
def pinStage1 (pinning : Nat) (stage1 : OpenedRound) (mainPins : ExtGlListList) : OpenedRound :=
  if pinning = 1 then (appendPinRows stage1 mainPins).round else stage1

/-- The preprocessed round the PCS opens: under pinning each fixed matrix with its values at
`z₀` appended as a third row. -/
def pinPrep (pinning : Nat) (prepOpt : PreprocessedOpt) (fixedPins : ExtGlListList) :
    PreprocessedOpt :=
  if pinning = 1 then
    match prepOpt with
    | .noPreprocessed => .noPreprocessed
    | .somePreprocessed r => .somePreprocessed (appendPinRows r fixedPins).round
  else prepOpt

/-- What the deployed entry checks of the pins under pinning: the stage-1 pins fit the stage-1
round, and the fixed pins fit the preprocessed round (and are empty without one). -/
def PinsFit (stage1 : OpenedRound) (prepOpt : PreprocessedOpt)
    (mainPins fixedPins : ExtGlListList) : Prop :=
  (appendPinRows stage1 mainPins).ok = 1 ∧
    match prepOpt with
    | .noPreprocessed => fixedPins = .nil
    | .somePreprocessed r => (appendPinRows r fixedPins).ok = 1

/-! ## The challenger states of a run -/

/-- The transcript hash's domain: inputs below `2^64` bytes. -/
def HashableLen (bs : ByteList) : Prop := byteListLen bs < 2 ^ 64

/-- The commit-phase β samples succeed: at every round, the input with the commitment and the
witness absorbed is hashable, and, when the PoW check passes, the extension sample after it
succeeds. -/
def BetasSampleOk (input : ByteList) : MerkleCapList → U64List → Nat → Prop
  | .nil, _, _ => True
  | .cons _ _, .nil, _ => True
  | .cons c rest, .cons w wrest, bits =>
    byteListLen (snocCap input c) + 8 < 2 ^ 64 ∧
      ((pcsCheckWitness (snocCap input c) w bits).ok = 1 →
        (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).ok = 1 ∧
        BetasSampleOk (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).state.input
          rest wrest bits)

/-- The bytes the PCS absorbs after `ζ`: the opened values of every round, in order. -/
def pcsObs (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) : ByteList :=
  roundOnto stage1 (roundOnto stage2 (roundOnto qOpened (prepOnto prepOpt .nil)))

/-- The widest opened row (`max_width`). -/
def pcsMaxW (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) : Nat :=
  let w2 := roundMaxWidth qOpened (roundMaxWidth stage2 (roundMaxWidth stage1 0))
  match prepOpt with
  | .noPreprocessed => w2
  | .somePreprocessed pr => roundMaxWidth pr w2

/-- The most openings at one height (`max_openings_per_height`). -/
def pcsMaxOpen (logDegrees : NatList) (logBlowup : Nat) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (pinning : Nat) : Nat :=
  maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil) logBlowup logDegrees
    prepOpt prepIndices pinning 0

/-- The challenger state after the column and opening challenges. -/
def pcsOpenState (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (logDegrees : NatList) (logBlowup : Nat)
    (prepIndices : OptIdxList) (pinning : Nat) : SampleExtNOut × SampleExtNOut :=
  let inp0 := byteListAppend postZetaInput (pcsObs stage1 stage2 qOpened prepOpt)
  let colRes := sampleExtN { input := inp0, output := .nil }
    (tensorNumChallenges (pcsMaxW stage1 stage2 qOpened prepOpt))
  (colRes, sampleExtN colRes.state
    (tensorNumChallenges (pcsMaxOpen logDegrees logBlowup prepOpt prepIndices pinning)))

/-- The commit-phase arities as the deployed transcript observes them: one word `1` per
commitment (`Pcs::obs_log_arities` iterates over the commitments). -/
def obsOnes (input : ByteList) : MerkleCapList → ByteList
  | .nil => input
  | .cons _ rest => obsOnes (snocU64 input (u64BytesOfU32 1)) rest

/-- **The challenger side condition of one PCS run** on the rounds the mirror opens: the input
after `ζ` and the opened values is hashable, the column and opening challenges are sampled
without exhausting the mirror's rejection fuel, so are the β challenges (`BetasSampleOk`), and
the input before the query PoW check is hashable with the witness absorbed. -/
def PcsSamplesOk (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : FriProof) (logDegrees : NatList) (logBlowup : Nat)
    (prepIndices : OptIdxList) (pinning commitPowBits : Nat) : Prop :=
  let inp0 := byteListAppend postZetaInput (pcsObs stage1 stage2 qOpened prepOpt)
  let st := pcsOpenState postZetaInput stage1 stage2 qOpened prepOpt logDegrees logBlowup
    prepIndices pinning
  HashableLen inp0 ∧ st.1.ok = 1 ∧ st.2.ok = 1 ∧
    BetasSampleOk st.2.state.input opening.commitPhaseCommits opening.commitPowWitnesses
      commitPowBits ∧
    (let betaRes := pcsBetas st.2.state.input opening.commitPhaseCommits
        opening.commitPowWitnesses commitPowBits
     let inp2 := obsOnes (byteListAppend betaRes.state.input
        (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits
     byteListLen inp2 + 8 < 2 ^ 64)

end Refine.Pcs

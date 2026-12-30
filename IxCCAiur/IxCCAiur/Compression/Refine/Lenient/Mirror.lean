import IxCCAiur.Compression.RecursionEntryPure
import IxCCAiur.Compression.WireBridge.CanonicalSchedule

/-! # The lenient mirror: the sampling path with a sampler-fuel parameter (`Refine.Lenient`)

The deployed samplers `Transcript::ch_sample_field` / `ch_sample_ext` reject words `≥ p` without
bound. The mirror's `CompressWrapPure.chSampleGl` is `chSampleGlFuel 64`: it gives up (`ok = 0`)
after 64 rejected words. CertiFRI's sampler gives up after `rejectionFuel = 256`.

This file copies every mirror function on a path from a root verifier down to a sampler with the
sampler fuel as a parameter: `chSampleGlF fuel = chSampleGlFuel fuel`, `chSampleExtF`,
`sampleExtNF`, `pcsBetasF`, `pcsFriVerifyF`, the three Fiat–Shamir functions,
`batchChallengesF`, `verifyShardWithFloorF`, `verifyShardsWithFloorF`, `verifyBatchWithFloorF`,
`verifyBatchBytesCoreF`, `verifyMultiStarkProofWithFloorF`, `verifyMultiStarkProofPureF` and
`aggrVerifyChildBytesF`. Every other function is the mirror's own.

At fuel `64` each copy is the mirror function (`…F_64`), so every theorem about the strict
mirror is a theorem about the lenient mirror at fuel `64`. -/

set_option autoImplicit false

namespace Refine.Lenient

open StarkWire CompressWrapPure RecursionEntryPure

/-- Rejection sampling of a canonical Goldilocks element with at most `fuel` words. -/
def chSampleGlF (fuel : Nat) (st : ChallengerState) : SampleGlOut :=
  chSampleGlFuel fuel st

/-- `chSampleExt` with sampler fuel `fuel` in place of `64`. -/
def chSampleExtF (fuel : Nat) (st : ChallengerState) : SampleExtOut :=
  let s0 := chSampleGlF fuel st
  if s0.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
  else
    let s1 := chSampleGlF fuel s0.state
    if s1.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
    else
      let s2 := chSampleGlF fuel s1.state
      if s2.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
      else
        { ok := 1
          r0 := s0.raw, r1 := s1.raw, r2 := s2.raw
          val := { c0 := s0.val, c1 := s1.val, c2 := s2.val }
          state := s2.state }

/-- `batchFiatShamir` with sampler fuel `fuel` in place of `64`. -/
def batchFiatShamirF (fuel : Nat) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) : BatchFsOut :=
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sl := chSampleExtF fuel { input := inp5, output := .nil }
  if sl.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExtF fuel { input := inp6, output := .nil }
    if sf.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, lch := sl.val, fch := sf.val, input := inp7 }

/-- `shardFiatShamir` with sampler fuel `fuel` in place of `64`. -/
def shardFiatShamirF (fuel : Nat) (input : ByteList) (shard : Nat) (s2 q : DigestBytesList)
    (accs : ExtGlList) : ShardFsOut :=
  let inp1 := snocU64 input (u64BytesOfU32 shard)
  let inp2 := snocCap inp1 s2
  let inp3 := byteListAppend inp2 (accsOnto accs .nil)
  let sa := chSampleExtF fuel { input := inp3, output := .nil }
  if sa.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  else
    let inp4 := snocCap sa.state.input q
    let sz := chSampleExtF fuel { input := inp4, output := .nil }
    if sz.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
    else
      { ok := 1, alpha := sa.val, zeta := sz.val, postZetaInput := sz.state.input }


/-- `sampleExtN` with sampler fuel `fuel` in place of `64`. -/
def sampleExtNF (fuel : Nat) (st : ChallengerState) : Nat → SampleExtNOut
  | 0 => { ok := 1, vals := .nil, state := st }
  | n + 1 =>
    let s := chSampleExtF fuel st
    if s.ok == 0 then { ok := 0, vals := .nil, state := st }
    else
      let t := sampleExtNF fuel s.state n
      { ok := t.ok, vals := .cons s.val t.vals, state := t.state }
termination_by structural n => n

/-- `pcsBetas` with sampler fuel `fuel` in place of `64`. -/
def pcsBetasF (fuel : Nat) (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat) :
    SampleExtNOut :=
  match comms with
  | .nil =>
    match witnesses with
    | .nil => { ok := 1, vals := .nil, state := { input := input, output := .nil } }
    | .cons _ _ => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
  | .cons c rest =>
    match witnesses with
    | .nil => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
    | .cons w wrest =>
      let pw := pcsCheckWitness (snocCap input c) w bits
      if pw.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
      else
        let sb := chSampleExtF fuel pw.state
        if sb.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
        else
          let tail := pcsBetasF fuel sb.state.input rest wrest bits
          { ok := tail.ok, vals := .cons sb.val tail.vals, state := tail.state }
termination_by structural comms

/-- The part of `pcsFriVerify` after the three samples: the query phase, given the column and
opening challenges and the folding challenges. It draws no fuel-dependent sample. -/
def pcsFriTail (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (opening : FriProof) (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) (distinctHs : NatList) (maxW maxOpen : Nat)
    (colRes openRes betaRes : SampleExtNOut) : Nat :=
  let colWeights := tensorWeights colRes.vals maxW
  let openWeights := tensorWeights openRes.vals maxOpen
  let inp1 := byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil)
  let inp2 := obsLogArities inp1 opening.commitPhaseOpenings
  let qpwRes := pcsCheckWitness inp2 opening.queryPowWitness queryPowBits
  if qpwRes.ok == 0 then 0 else
  let arities := extractStepArities opening.commitPhaseOpenings
  let logFinal := logBlowup + logFinalPolyLen
  let logGmax := sumNatList arities + logFinal
  if logGmax ≥ 33 then 0
  else if heightsFit logDegrees logBlowup logGmax == 0 then 0
  else
    let indices := sampleQueryIndices qpwRes.state numQueries logGmax
    match opening.inputOpenings with
    | .cons boS1 (.cons boS2 (.cons boQ io3)) =>
      let hall := heightsAll logDegrees logBlowup
      if mmcsVerifyMulti s1c boS1.openedValues hall indices boS1.openingProof logGmax == 0 then 0
      else if mmcsVerifyMulti s2c boS2.openedValues hall indices boS2.openingProof logGmax == 0 then 0
      else if mmcsVerifyMulti qc boQ.openedValues hall indices boQ.openingProof logGmax == 0 then 0
      else
        let pCheck : PrepBatchCheckOut := match prepOpt with
          | .noPreprocessed =>
            match io3 with
            | .nil => { ok := 1, rows := .nil }
            | .cons _ _ => { ok := 0, rows := .nil }
          | .somePreprocessed _ =>
            match io3 with
            | .cons boP .nil =>
              let ph := heightsPrep logDegrees logBlowup prepIndices
              let lp := heightsMax ph
              let pIndices := dropIndexBits indices (logGmax - lp)
              let ok := mmcsVerifyMulti prepCommit boP.openedValues ph pIndices boP.openingProof lp
              { ok := ok, rows := boP.openedValues }
            | _ => { ok := 0, rows := .nil }
        if pCheck.ok == 0 then 0
        else
          let initBuckets := buildInitBuckets distinctHs openWeights
          let heightInfos := buildHeightInfos distinctHs logBlowup zeta
          let stepSibs := extractStepSibs opening.commitPhaseOpenings
          let qLoop := queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues pCheck.rows
            stepSibs arities initBuckets heightInfos colWeights stage1 stage2 qOpened prepOpt
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betaRes.vals opening.finalPoly
            pinning z0
          if qLoop.ok == 0 then 0
          else verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
            indices logGmax maxLogArity
    | _ => 0

/-- `pcsFriVerify` with sampler fuel `fuel` in place of `64`. -/
def pcsFriVerifyF (fuel : Nat) (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : Nat :=
  let numRounds := merkleCapListLen opening.commitPhaseCommits
  let prepCnt := match prepOpt with | .noPreprocessed => 0 | .somePreprocessed _ => 1
  if u64ListLen opening.commitPowWitnesses != numRounds then 0
  else if batchOpeningListLen opening.inputOpenings != 3 + prepCnt then 0
  else if commitStepListLen opening.commitPhaseOpenings != numRounds then 0
  else if extGlListLen opening.finalPoly != pow2NatExact logFinalPolyLen then 0
  else
    let obs := roundOnto stage1 (roundOnto stage2 (roundOnto qOpened (prepOnto prepOpt .nil)))
    let inp0 := byteListAppend postZetaInput obs
    let distinctHs := collectHeightsDesc logDegrees logBlowup .nil
    let maxW0 := roundMaxWidth stage1 0
    let maxW1 := roundMaxWidth stage2 maxW0
    let maxW2 := roundMaxWidth qOpened maxW1
    let maxW := match prepOpt with
      | .noPreprocessed => maxW2
      | .somePreprocessed pr => roundMaxWidth pr maxW2
    let maxOpen := maxOpeningsAcrossHeights distinctHs logBlowup logDegrees prepOpt prepIndices pinning 0
    let kCol := tensorNumChallenges maxW
    let kOpen := tensorNumChallenges maxOpen
    if kCol + kOpen ≥ 33 then 0 else
    let colRes := sampleExtNF fuel { input := inp0, output := .nil } kCol
    if colRes.ok == 0 then 0 else
    let openRes := sampleExtNF fuel colRes.state kOpen
    if openRes.ok == 0 then 0 else
    let betaRes := pcsBetasF fuel openRes.state.input opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits
    if betaRes.ok == 0 then 0 else
    pcsFriTail stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit prepIndices logDegrees
      zeta logBlowup logFinalPolyLen maxLogArity numQueries queryPowBits pinning z0 distinctHs maxW
      maxOpen colRes openRes betaRes
/-- `pinnedFiatShamir` with sampler fuel `fuel` in place of `64`. -/
def pinnedFiatShamirF (fuel : Nat) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sz := chSampleExtF fuel { input := inp5, output := .nil }
  if sz.ok == 0 then bad
  else
    let pins := roundOnto pinned .nil
    let st : ChallengerState := match pins with
      | .nil => sz.state
      | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
    let sl := chSampleExtF fuel st
    if sl.ok == 0 then bad
    else
      let inp6 := byteListAppend sl.state.input
        (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
      let sf := chSampleExtF fuel { input := inp6, output := .nil }
      if sf.ok == 0 then bad
      else
        let inp7 := byteListAppend sf.state.input
          (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
        { ok := 1, z0 := sz.val, lch := sl.val, fch := sf.val, input := inp7 }

/-- `batchChallenges` with sampler fuel `fuel` in place of `64`. -/
def batchChallengesF (fuel : Nat) (sys : SysKey) (headers : ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := optCommitCap sys.prepCommit
  if sys.params.pinning == 1 then
    if pinsOk sys.circuits sys.prepIndices headers pinned == 0 then bad
    else pinnedFiatShamirF fuel sys.transcriptLimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => bad
    | .nil =>
      let bfs := batchFiatShamirF fuel sys.transcriptLimbs prepCap headers messages
      { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input }

/-- `verifyShardWithFloor` with sampler fuel `fuel` in place of `64`. -/
def verifyShardWithFloorF (fuel : Nat) (enforceFloor : Nat) (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    VerifyShardOut :=
  let bad : VerifyShardOut := { ok := 0, lastAcc := extZero }
  let p := sys.params
  if p.capHeight != 0 then bad
  else if p.maxLogArity == 0 || p.maxLogArity > 3 then bad
  else if p.logBlowup < 1 || p.numQueries < 1 || p.commitPowBits > 32 || p.queryPowBits > 32 then bad
  else if enforceFloor != 0 && checkSecurityFloor p == 0 then bad
  else
    let numCircuits := extGlListLen proof.intermediateAccs
    if numCircuits == 0 then bad
    else if openedRoundLen proof.stage1Opened != numCircuits then bad
    else if openedRoundLen proof.stage2Opened != numCircuits then bad
    else if openedRoundLen proof.quotientOpened != numCircuits then bad
    else if assertBits proof.active == 0 then bad
    else if natListLen proof.active != sysCircuitListLen sys.circuits then bad
    else
      let ac := selectActiveCircuits sys.circuits proof.active
      let ap := selectActivePrep sys.prepIndices proof.active
      if ac.ok == 0 || ap.ok == 0 then bad
      else if sysCircuitListLen ac.circuits != numCircuits then bad
      else if assertSameNatList header.active proof.active == 0 then bad
      else if assertSameCap header.stage1 proof.commitments.stage1 == 0 then bad
      else if assertSameNatList header.logDegrees proof.logDegrees == 0 then bad
      else if assertLogDegreesOk proof.logDegrees == 0 then bad
      else if countOnes proof.active != natListLen proof.logDegrees then bad
      else
        let prepMatch := match sys.prepCommit, proof.preprocessedOpened with
          | .noCommit, .noPreprocessed => 1
          | .someCommit _, .somePreprocessed _ => 1
          | _, _ => 0
        if prepMatch == 0 then bad
        else
          let fs := shardFiatShamirF fuel input shard proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
          if fs.ok == 0 || extIsZero fs.zeta == 1 then bad
          else
            let acc0Res := claimsAcc extZero header.claims lch fch
            if acc0Res.ok == 0 then bad
            else if oodLoop ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
              proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
              acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0 then bad
            else
              let po := pinnedOpenings p.pinning z0 proof.logDegrees p.logBlowup ac.circuits
                ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
              if po.ok == 0 then bad
              else if pcsFriVerifyF fuel fs.postZetaInput po.stage1 proof.stage2Opened
                proof.quotientOpened po.prepOpt proof.openingProof
                proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
                p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                p.commitPowBits p.queryPowBits p.pinning z0 == 0 then bad
              else { ok := 1, lastAcc := lastAcc proof.intermediateAccs }

/-- `verifyShardsWithFloor` with sampler fuel `fuel` in place of `64`. -/
def verifyShardsWithFloorF (fuel : Nat) (enforceFloor : Nat) (sys : SysKey) (headers : ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => { ok := 1, lastAcc := acc }
    | .cons _ _ => { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      let r := verifyShardWithFloorF fuel enforceFloor sys h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, lastAcc := extZero }
      else verifyShardsWithFloorF fuel enforceFloor sys hrest prest (restPins pinned) (shard + 1) input
        lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

/-- `verifyBatchWithFloor` with sampler fuel `fuel` in place of `64`. -/
def verifyBatchWithFloorF (fuel : Nat) (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) : VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else if lookupsCountOk sys.circuits == 0 then bad
  else if circuitCallPullsOk sys.circuits == 0 then bad
  else if batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 == 0 then bad
  else if rowBudgetOkWithFloor enforceFloor sys batch.headers == 0 then bad
  else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then bad
  else if assertNoForbiddenMemseg sys.circuits == 0 then bad
  else
    let romWidths := systemRomWidths sys.circuits
    let cw := assertClosureWidthsLoop batch.messages romWidths 0
    if cw.fst == 0 || cw.snd > numShards * natListLen romWidths then bad
    else if assertUnsegmentedRomShardsOk sys.circuits batch.headers == 0 then bad
    else
      let bch := batchChallengesF fuel sys batch.headers batch.messages batch.pinned
      if bch.ok == 0 then bad
      else
        let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
        if mAcc.ok == 0 then bad
        else
          let total := verifyShardsWithFloorF fuel enforceFloor sys batch.headers batch.proofs
            batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
          if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
          else { ok := 1, claims := batchClaims batch.headers }

/-- `verifyBatchBytesCore` with sampler fuel `fuel` in place of `64`. -/
def verifyBatchBytesCoreF (fuel : Nat) (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else
        let vb := verifyBatchWithFloorF fuel enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- `verifyMultiStarkProofWithFloor` with sampler fuel `fuel` in place of `64`. -/
def verifyMultiStarkProofWithFloorF (fuel : Nat) (enforceFloor : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCoreF fuel enforceFloor sysBytes claimsBytes proofBytes

/-- `verifyMultiStarkProofPure` with sampler fuel `fuel` in place of `64`. -/
def verifyMultiStarkProofPureF (fuel : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyMultiStarkProofWithFloorF fuel 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

/-- `aggrVerifyChildBytes` with sampler fuel `fuel` in place of `64`. -/
def aggrVerifyChildBytesF (fuel : Nat) (kind : Nat) (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  let expected := if kind == 0 then ixvmVkDigest else selfVkDigest
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) expected == 0 then 0
  else verifyBatchBytesCoreF fuel 1 sysBytes claimsBytes proofBytes

/-! ## At fuel `64` the lenient mirror is the mirror -/

theorem chSampleGlF_64 : chSampleGlF 64 = chSampleGl := rfl

theorem chSampleExtF_64 : chSampleExtF 64 = chSampleExt := rfl

theorem batchFiatShamirF_64 : batchFiatShamirF 64 = batchFiatShamir := by
  funext
  simp only [batchFiatShamirF, batchFiatShamir, chSampleExtF_64]
  rfl

theorem shardFiatShamirF_64 : shardFiatShamirF 64 = shardFiatShamir := by
  funext
  simp only [shardFiatShamirF, shardFiatShamir, chSampleExtF_64]
  rfl

theorem pinnedFiatShamirF_64 : pinnedFiatShamirF 64 = pinnedFiatShamir := by
  funext
  simp only [pinnedFiatShamirF, pinnedFiatShamir, chSampleExtF_64]
  rfl

theorem sampleExtNF_64 : sampleExtNF 64 = sampleExtN := by
  funext st n
  induction n generalizing st with
  | zero => rfl
  | succ n ih => simp only [sampleExtNF, sampleExtN, chSampleExtF_64, ih]

theorem pcsBetasF_64 : pcsBetasF 64 = pcsBetas := by
  funext input comms witnesses bits
  induction comms generalizing input witnesses with
  | nil => cases witnesses <;> rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest => simp only [pcsBetasF, pcsBetas, chSampleExtF_64, ih]

theorem pcsFriVerifyF_64 : pcsFriVerifyF 64 = pcsFriVerify := by
  funext
  simp only [pcsFriVerifyF, pcsFriTail, pcsFriVerify, pow2NatSmall_eq_pow2NatExact, sampleExtNF_64,
    pcsBetasF_64]
  rfl

theorem batchChallengesF_64 : batchChallengesF 64 = batchChallenges := by
  funext
  simp only [batchChallengesF, batchChallenges, pinnedFiatShamirF_64, batchFiatShamirF_64]
  rfl

theorem verifyShardWithFloorF_64 : verifyShardWithFloorF 64 = verifyShardWithFloor := by
  funext
  simp only [verifyShardWithFloorF, verifyShardWithFloor, shardFiatShamirF_64, pcsFriVerifyF_64]
  rfl

theorem verifyShardsWithFloorF_64 : verifyShardsWithFloorF 64 = verifyShardsWithFloor := by
  funext enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  induction headers generalizing proofs pinned shard acc with
  | nil => cases proofs <;> rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      simp only [verifyShardsWithFloorF, verifyShardsWithFloor, verifyShardWithFloorF_64, ih]

theorem verifyBatchWithFloorF_64 : verifyBatchWithFloorF 64 = verifyBatchWithFloor := by
  funext
  simp only [verifyBatchWithFloorF, verifyBatchWithFloor, batchChallengesF_64,
    verifyShardsWithFloorF_64]

theorem verifyBatchBytesCoreF_64 : verifyBatchBytesCoreF 64 = verifyBatchBytesCore := by
  funext
  simp only [verifyBatchBytesCoreF, verifyBatchBytesCore, verifyBatchWithFloorF_64]

theorem verifyMultiStarkProofWithFloorF_64 :
    verifyMultiStarkProofWithFloorF 64 = verifyMultiStarkProofWithFloor := by
  funext
  simp only [verifyMultiStarkProofWithFloorF, verifyMultiStarkProofWithFloor,
    verifyBatchBytesCoreF_64]

theorem verifyMultiStarkProofPureF_64 : verifyMultiStarkProofPureF 64 = verifyMultiStarkProofPure := by
  funext
  simp only [verifyMultiStarkProofPureF, verifyMultiStarkProofPure,
    verifyMultiStarkProofWithFloorF_64]

theorem aggrVerifyChildBytesF_64 : aggrVerifyChildBytesF 64 = aggrVerifyChildBytes := by
  funext
  simp only [aggrVerifyChildBytesF, aggrVerifyChildBytes, verifyBatchBytesCoreF_64]

/-- Re-export of the pure canonical FRI fold schedule (`WireBridge.foldScheduleFromNat`) for
`Refine.Lenient` and `Refine.Outer` refinement proofs. -/
abbrev foldScheduleFromNat := WireBridge.foldScheduleFromNat

/-- Re-export of `WireBridge.foldScheduleNat` (`Cryptix.CertiFRI.foldSchedule` mirror). -/
abbrev foldScheduleNat := WireBridge.foldScheduleNat

/-- Re-export of `WireBridge.canonicalScheduleOk` (`D3` §2 / M1). -/
abbrev canonicalScheduleOk := WireBridge.canonicalScheduleOk

end Refine.Lenient

import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Refine.Lenient.Mirror

/-! # Oracle- and Fuel-Parameterized Lenient Mirror (`Refine.LenientG`)

Combines the oracle parameterization of `CompressWrapPureG` with the rejection-sampler fuel
parameter of `Refine.Lenient.Mirror`. Every definition in `Refine.Lenient.Mirror` is parameterized
by an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn` and a sampler fuel
`fuel : Nat`, reusing `CompressWrapPureG`'s fuel-independent helpers (`chSampleGlFuelG`,
`pcsCheckWitnessG`, `sampleQueryIndicesG`, `mmcsVerifyMultiG`, `verifyCommitMultiG`) and
`StarkWire` / `CompressWrapPure`'s hash-free definitions directly. Also provides the companion
`chSampleGlFuelGF`, `verifyRootBytesWithFloorGF`, and `verifyRootBytesGF` wrappers matching
`CompressWrapPureG`.

1. **Specialization (`*_keyedDigest`):** instantiating `G = Cryptix.CertiFRI.P3.Encoding.keyedDigest`
   recovers the exact `Refine.Lenient.*F` function (and `Refine.Lenient.pcsFriTail` for
   `pcsFriTailG`) unconditionally at every `fuel`.
2. **Strict fuel (`*_64`):** instantiating `fuel = 64` recovers the exact `CompressWrapPureG.*G`
   function for every oracle `G`.
3. **Domain congruence (`*_congr`):** any two oracles satisfying
   `CompressWrapPureG.AgreeOnV6Batch G₁ G₂` agree on every definition at every `fuel`.
4. **Fuel monotonicity (`*_mono`, `*_eq_pureG_of_le`):** if `k ≤ k'` and a computation succeeds
   (`.ok ≠ 0` or result `≠ 0`) at fuel `k`, it returns the exact same value at fuel `k'`; in
   particular, success at `fuel ≤ 64` equals the strict `CompressWrapPureG.*G` result.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false

namespace Refine.LenientG

open StarkWire CompressWrapPure CompressWrapPureG RecursionEntryPure Refine.Lenient

/-! ## Section 1: Oracle- and Fuel-Parameterized Definitions -/

/-- Rejection sampling of a canonical Goldilocks element with at most `fuel` words against `G`. -/
def chSampleGlFuelGF (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) : SampleGlOut :=
  chSampleGlFuelG G fuel st

/-- `Refine.Lenient.chSampleGlF` parameterized by `G`. -/
def chSampleGlGF (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) : SampleGlOut :=
  chSampleGlFuelG G fuel st

/-- `Refine.Lenient.chSampleExtF` parameterized by `G`. -/
def chSampleExtGF (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) : SampleExtOut :=
  let s0 := chSampleGlGF G fuel st
  if s0.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
  else
    let s1 := chSampleGlGF G fuel s0.state
    if s1.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
    else
      let s2 := chSampleGlGF G fuel s1.state
      if s2.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
      else
        { ok := 1
          r0 := s0.raw, r1 := s1.raw, r2 := s2.raw
          val := { c0 := s0.val, c1 := s1.val, c2 := s2.val }
          state := s2.state }

/-- `Refine.Lenient.batchFiatShamirF` parameterized by `G`. -/
def batchFiatShamirGF (G : ByteOracleFn) (fuel : Nat) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) : BatchFsOut :=
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sl := chSampleExtGF G fuel { input := inp5, output := .nil }
  if sl.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExtGF G fuel { input := inp6, output := .nil }
    if sf.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, lch := sl.val, fch := sf.val, input := inp7 }

/-- `Refine.Lenient.shardFiatShamirF` parameterized by `G`. -/
def shardFiatShamirGF (G : ByteOracleFn) (fuel : Nat) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) : ShardFsOut :=
  let inp1 := snocU64 input (u64BytesOfU32 shard)
  let inp2 := snocCap inp1 s2
  let inp3 := byteListAppend inp2 (accsOnto accs .nil)
  let sa := chSampleExtGF G fuel { input := inp3, output := .nil }
  if sa.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  else
    let inp4 := snocCap sa.state.input q
    let sz := chSampleExtGF G fuel { input := inp4, output := .nil }
    if sz.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
    else
      { ok := 1, alpha := sa.val, zeta := sz.val, postZetaInput := sz.state.input }

/-- `Refine.Lenient.sampleExtNF` parameterized by `G`. -/
def sampleExtNGF (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) : Nat → SampleExtNOut
  | 0 => { ok := 1, vals := .nil, state := st }
  | n + 1 =>
    let s := chSampleExtGF G fuel st
    if s.ok == 0 then { ok := 0, vals := .nil, state := st }
    else
      let t := sampleExtNGF G fuel s.state n
      { ok := t.ok, vals := .cons s.val t.vals, state := t.state }
termination_by structural n => n

/-- `Refine.Lenient.pcsBetasF` parameterized by `G`. -/
def pcsBetasGF (G : ByteOracleFn) (fuel : Nat) (input : ByteList) (comms : MerkleCapList)
    (witnesses : U64List) (bits : Nat) : SampleExtNOut :=
  match comms with
  | .nil =>
    match witnesses with
    | .nil => { ok := 1, vals := .nil, state := { input := input, output := .nil } }
    | .cons _ _ => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
  | .cons c rest =>
    match witnesses with
    | .nil => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
    | .cons w wrest =>
      let pw := pcsCheckWitnessG G (snocCap input c) w bits
      if pw.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
      else
        let sb := chSampleExtGF G fuel pw.state
        if sb.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
        else
          let tail := pcsBetasGF G fuel sb.state.input rest wrest bits
          { ok := tail.ok, vals := .cons sb.val tail.vals, state := tail.state }
termination_by structural comms

/-- `Refine.Lenient.pcsFriTail` parameterized by `G`. Draws no fuel-dependent rejection sample. -/
def pcsFriTailG (G : ByteOracleFn) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) (distinctHs : NatList) (maxW maxOpen : Nat)
    (colRes openRes betaRes : SampleExtNOut) : Nat :=
  let colWeights := tensorWeights colRes.vals maxW
  let openWeights := tensorWeights openRes.vals maxOpen
  let inp1 := byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil)
  let inp2 := obsLogArities inp1 opening.commitPhaseOpenings
  let qpwRes := pcsCheckWitnessG G inp2 opening.queryPowWitness queryPowBits
  if qpwRes.ok == 0 then 0 else
  let arities := extractStepArities opening.commitPhaseOpenings
  let logFinal := logBlowup + logFinalPolyLen
  let logGmax := sumNatList arities + logFinal
  if logGmax ≥ 33 then 0
  else if heightsFit logDegrees logBlowup logGmax == 0 then 0
  else
    let indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
    match opening.inputOpenings with
    | .cons boS1 (.cons boS2 (.cons boQ io3)) =>
      let hall := heightsAll logDegrees logBlowup
      if mmcsVerifyMultiG G s1c boS1.openedValues hall indices boS1.openingProof logGmax == 0 then 0
      else if mmcsVerifyMultiG G s2c boS2.openedValues hall indices boS2.openingProof logGmax == 0 then 0
      else if mmcsVerifyMultiG G qc boQ.openedValues hall indices boQ.openingProof logGmax == 0 then 0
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
              let ok := mmcsVerifyMultiG G prepCommit boP.openedValues ph pIndices boP.openingProof lp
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
          else verifyCommitMultiG G opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
            indices logGmax maxLogArity
    | _ => 0

/-- `Refine.Lenient.pcsFriVerifyF` parameterized by `G`. -/
def pcsFriVerifyGF (G : ByteOracleFn) (fuel : Nat) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : FriProof)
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
    let colRes := sampleExtNGF G fuel { input := inp0, output := .nil } kCol
    if colRes.ok == 0 then 0 else
    let openRes := sampleExtNGF G fuel colRes.state kOpen
    if openRes.ok == 0 then 0 else
    let betaRes := pcsBetasGF G fuel openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses commitPowBits
    if betaRes.ok == 0 then 0 else
    pcsFriTailG G stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit prepIndices logDegrees
      zeta logBlowup logFinalPolyLen maxLogArity numQueries queryPowBits pinning z0 distinctHs maxW
      maxOpen colRes openRes betaRes

/-- `Refine.Lenient.pinnedFiatShamirF` parameterized by `G`. -/
def pinnedFiatShamirGF (G : ByteOracleFn) (fuel : Nat) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sz := chSampleExtGF G fuel { input := inp5, output := .nil }
  if sz.ok == 0 then bad
  else
    let pins := roundOnto pinned .nil
    let st : ChallengerState := match pins with
      | .nil => sz.state
      | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
    let sl := chSampleExtGF G fuel st
    if sl.ok == 0 then bad
    else
      let inp6 := byteListAppend sl.state.input
        (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
      let sf := chSampleExtGF G fuel { input := inp6, output := .nil }
      if sf.ok == 0 then bad
      else
        let inp7 := byteListAppend sf.state.input
          (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
        { ok := 1, z0 := sz.val, lch := sl.val, fch := sf.val, input := inp7 }

/-- `Refine.Lenient.batchChallengesF` parameterized by `G`. -/
def batchChallengesGF (G : ByteOracleFn) (fuel : Nat) (sys : SysKey) (headers : ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := optCommitCap sys.prepCommit
  if sys.params.pinning == 1 then
    if pinsOk sys.circuits sys.prepIndices headers pinned == 0 then bad
    else pinnedFiatShamirGF G fuel sys.transcriptLimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => bad
    | .nil =>
      let bfs := batchFiatShamirGF G fuel sys.transcriptLimbs prepCap headers messages
      { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input }

/-- `Refine.Lenient.verifyShardWithFloorF` parameterized by `G`. -/
def verifyShardWithFloorGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat) (sys : SysKey)
    (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) : VerifyShardOut :=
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
          let fs := shardFiatShamirGF G fuel input shard proof.commitments.stage2
            proof.commitments.quotient proof.intermediateAccs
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
              else if pcsFriVerifyGF G fuel fs.postZetaInput po.stage1 proof.stage2Opened
                proof.quotientOpened po.prepOpt proof.openingProof
                proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
                p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                p.commitPowBits p.queryPowBits p.pinning z0 == 0 then bad
              else { ok := 1, lastAcc := lastAcc proof.intermediateAccs }

/-- `Refine.Lenient.verifyShardsWithFloorF` parameterized by `G`. -/
def verifyShardsWithFloorGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat) (sys : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => { ok := 1, lastAcc := acc }
    | .cons _ _ => { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      let r := verifyShardWithFloorGF G fuel enforceFloor sys h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, lastAcc := extZero }
      else verifyShardsWithFloorGF G fuel enforceFloor sys hrest prest (restPins pinned) (shard + 1)
        input lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

/-- `Refine.Lenient.verifyBatchWithFloorF` parameterized by `G`. -/
def verifyBatchWithFloorGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat) (sys : SysKey)
    (batch : BatchProof) : VerifyBatchOut :=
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
      let bch := batchChallengesGF G fuel sys batch.headers batch.messages batch.pinned
      if bch.ok == 0 then bad
      else
        let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
        if mAcc.ok == 0 then bad
        else
          let total := verifyShardsWithFloorGF G fuel enforceFloor sys batch.headers batch.proofs
            batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
          if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
          else { ok := 1, claims := batchClaims batch.headers }

/-- `CompressWrapPureG.verifyRootBytesWithFloorG` with sampler fuel `fuel` in place of `64`. -/
def verifyRootBytesWithFloorGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
     r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0 then 0
  else
    let stmt := computeStatementDigest keyBytes claimsBytes
    if stmt.w0 != s0 || stmt.w1 != s1 || stmt.w2 != s2 || stmt.w3 != s3 ||
       stmt.w4 != s4 || stmt.w5 != s5 || stmt.w6 != s6 || stmt.w7 != s7 then 0
    else
      let pSys := readSystem keyBytes
      if pSys.ok == 0 then 0
      else
        let pClaims := readClaims claimsBytes
        if pClaims.ok == 0 then 0
        else
          let pBatch := readBatchProof pSys.val.params.pinning proofBytes
          if pBatch.ok == 0 then 0
          else
            let vb := verifyBatchWithFloorGF G fuel enforceFloor pSys.val pBatch.val
            if vb.ok == 0 then 0
            else assertSameClaims vb.claims pClaims.val

/-- `CompressWrapPureG.verifyRootBytesG` with sampler fuel `fuel` in place of `64`. -/
def verifyRootBytesGF (G : ByteOracleFn) (fuel : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyRootBytesWithFloorGF G fuel 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

/-- `Refine.Lenient.verifyBatchBytesCoreF` parameterized by `G`. -/
def verifyBatchBytesCoreGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else
        let vb := verifyBatchWithFloorGF G fuel enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- `Refine.Lenient.verifyMultiStarkProofWithFloorF` parameterized by `G`.
Keeps the two outer plain `blake3HashBytes` checks on `sysBytes` and `claimsBytes` concrete. -/
def verifyMultiStarkProofWithFloorGF (G : ByteOracleFn) (fuel : Nat) (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCoreGF G fuel enforceFloor sysBytes claimsBytes proofBytes

/-- `Refine.Lenient.verifyMultiStarkProofPureF` parameterized by `G`. -/
def verifyMultiStarkProofPureGF (G : ByteOracleFn) (fuel : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyMultiStarkProofWithFloorGF G fuel 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

/-- `Refine.Lenient.aggrVerifyChildBytesF` parameterized by `G`.
Keeps the outer plain `blake3HashBytes` check on `sysBytes` concrete. -/
def aggrVerifyChildBytesGF (G : ByteOracleFn) (fuel : Nat) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  let expected := if kind == 0 then ixvmVkDigest else selfVkDigest
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) expected == 0 then 0
  else verifyBatchBytesCoreGF G fuel 1 sysBytes claimsBytes proofBytes

/-! ## Section 2: Specialization at `Cryptix.CertiFRI.P3.Encoding.keyedDigest` -/

theorem chSampleGlFuelGF_keyedDigest (fuel : Nat) :
    chSampleGlFuelGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = chSampleGlFuel fuel := by
  funext st
  exact chSampleGlFuelG_keyedDigest fuel st

theorem chSampleGlGF_keyedDigest (fuel : Nat) :
    chSampleGlGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = chSampleGlF fuel := by
  funext st
  exact chSampleGlFuelG_keyedDigest fuel st

theorem chSampleExtGF_keyedDigest (fuel : Nat) :
    chSampleExtGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = chSampleExtF fuel := by
  funext st
  unfold chSampleExtGF chSampleExtF
  simp only [chSampleGlGF_keyedDigest]

theorem batchFiatShamirGF_keyedDigest (fuel : Nat) :
    batchFiatShamirGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = batchFiatShamirF fuel := by
  funext tlimbs prep headers messages
  unfold batchFiatShamirGF batchFiatShamirF
  simp only [chSampleExtGF_keyedDigest]

theorem shardFiatShamirGF_keyedDigest (fuel : Nat) :
    shardFiatShamirGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = shardFiatShamirF fuel := by
  funext input shard s2 q accs
  unfold shardFiatShamirGF shardFiatShamirF
  simp only [chSampleExtGF_keyedDigest]

theorem sampleExtNGF_keyedDigest (fuel : Nat) :
    sampleExtNGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = sampleExtNF fuel := by
  funext st n
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    unfold sampleExtNGF sampleExtNF
    simp only [chSampleExtGF_keyedDigest, ih]

theorem pcsBetasGF_keyedDigest (fuel : Nat) :
    pcsBetasGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = pcsBetasF fuel := by
  funext input comms witnesses bits
  induction comms generalizing input witnesses with
  | nil => cases witnesses <;> rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest =>
      unfold pcsBetasGF pcsBetasF
      simp only [pcsCheckWitnessG_keyedDigest, chSampleExtGF_keyedDigest, ih]

theorem pcsFriTailG_keyedDigest :
    pcsFriTailG Cryptix.CertiFRI.P3.Encoding.keyedDigest = pcsFriTail := by
  funext stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit prepIndices logDegrees zeta
    logBlowup logFinalPolyLen maxLogArity numQueries queryPowBits pinning z0 distinctHs maxW
    maxOpen colRes openRes betaRes
  unfold pcsFriTailG pcsFriTail
  simp only [pcsCheckWitnessG_keyedDigest, sampleQueryIndicesG_keyedDigest,
    mmcsVerifyMultiG_keyedDigest, verifyCommitMultiG_keyedDigest]
  cases prepOpt <;> cases hio : opening.inputOpenings with
  | nil => rfl
  | cons _ r1 =>
    cases r1 with
    | nil => rfl
    | cons _ r2 =>
      cases r2 with
      | nil => rfl
      | cons _ r3 =>
        rcases r3 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

theorem pcsFriVerifyGF_keyedDigest (fuel : Nat) :
    pcsFriVerifyGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = pcsFriVerifyF fuel := by
  funext postZetaInput stage1 stage2 qOpened prepOpt
  funext
  unfold pcsFriVerifyGF pcsFriVerifyF
  simp only [sampleExtNGF_keyedDigest, pcsBetasGF_keyedDigest, pcsFriTailG_keyedDigest]
  cases prepOpt <;> rfl

theorem pinnedFiatShamirGF_keyedDigest (fuel : Nat) :
    pinnedFiatShamirGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = pinnedFiatShamirF fuel := by
  funext tlimbs prep headers messages pinned
  unfold pinnedFiatShamirGF pinnedFiatShamirF
  simp only [chSampleExtGF_keyedDigest]
  cases roundOnto pinned .nil <;> rfl

theorem batchChallengesGF_keyedDigest (fuel : Nat) :
    batchChallengesGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = batchChallengesF fuel := by
  funext sys headers messages pinned
  unfold batchChallengesGF batchChallengesF
  simp only [pinnedFiatShamirGF_keyedDigest, batchFiatShamirGF_keyedDigest]
  cases pinned <;> rfl

theorem verifyShardWithFloorGF_keyedDigest (fuel : Nat) :
    verifyShardWithFloorGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = verifyShardWithFloorF fuel := by
  funext enforceFloor sys header shard proof input lch fch z0 pins
  unfold verifyShardWithFloorGF verifyShardWithFloorF
  simp only [shardFiatShamirGF_keyedDigest, pcsFriVerifyGF_keyedDigest]
  cases sys.prepCommit <;> cases proof.preprocessedOpened <;> rfl

theorem verifyShardsWithFloorGF_keyedDigest (fuel : Nat) :
    verifyShardsWithFloorGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = verifyShardsWithFloorF fuel := by
  funext enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  induction headers generalizing proofs pinned shard acc with
  | nil => cases proofs <;> rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      unfold verifyShardsWithFloorGF verifyShardsWithFloorF
      simp only [verifyShardWithFloorGF_keyedDigest, ih]

theorem verifyBatchWithFloorGF_keyedDigest (fuel : Nat) :
    verifyBatchWithFloorGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = verifyBatchWithFloorF fuel := by
  funext enforceFloor sys batch
  unfold verifyBatchWithFloorGF verifyBatchWithFloorF
  simp only [batchChallengesGF_keyedDigest, verifyShardsWithFloorGF_keyedDigest]

theorem verifyBatchBytesCoreGF_keyedDigest (fuel : Nat) :
    verifyBatchBytesCoreGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = verifyBatchBytesCoreF fuel := by
  funext enforceFloor keyBytes claimsBytes proofBytes
  unfold verifyBatchBytesCoreGF verifyBatchBytesCoreF
  simp only [verifyBatchWithFloorGF_keyedDigest]

theorem verifyMultiStarkProofWithFloorGF_keyedDigest (fuel : Nat) :
    verifyMultiStarkProofWithFloorGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel =
      verifyMultiStarkProofWithFloorF fuel := by
  funext enforceFloor systemDigest claimsDigest sysBytes claimsBytes proofBytes
  unfold verifyMultiStarkProofWithFloorGF verifyMultiStarkProofWithFloorF
  simp only [verifyBatchBytesCoreGF_keyedDigest]

theorem verifyMultiStarkProofPureGF_keyedDigest (fuel : Nat) :
    verifyMultiStarkProofPureGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel =
      verifyMultiStarkProofPureF fuel := by
  funext systemDigest claimsDigest sysBytes claimsBytes proofBytes
  exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (verifyMultiStarkProofWithFloorGF_keyedDigest fuel) 1) systemDigest) claimsDigest)
    sysBytes) claimsBytes) proofBytes

theorem aggrVerifyChildBytesGF_keyedDigest (fuel : Nat) :
    aggrVerifyChildBytesGF Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel = aggrVerifyChildBytesF fuel := by
  funext kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes
  unfold aggrVerifyChildBytesGF aggrVerifyChildBytesF
  simp only [verifyBatchBytesCoreGF_keyedDigest]

/-! ## Section 3: Strict Fuel `64` Recovers `CompressWrapPureG` -/

theorem chSampleGlFuelGF_64 (G : ByteOracleFn) : chSampleGlFuelGF G 64 = chSampleGlG G := rfl

theorem chSampleGlGF_64 (G : ByteOracleFn) : chSampleGlGF G 64 = chSampleGlG G := rfl

theorem chSampleExtGF_64 (G : ByteOracleFn) : chSampleExtGF G 64 = chSampleExtG G := rfl

theorem batchFiatShamirGF_64 (G : ByteOracleFn) : batchFiatShamirGF G 64 = batchFiatShamirG G := by
  funext
  simp only [batchFiatShamirGF, batchFiatShamirG, chSampleExtGF_64]
  rfl

theorem shardFiatShamirGF_64 (G : ByteOracleFn) : shardFiatShamirGF G 64 = shardFiatShamirG G := by
  funext
  simp only [shardFiatShamirGF, shardFiatShamirG, chSampleExtGF_64]
  rfl

theorem sampleExtNGF_64 (G : ByteOracleFn) : sampleExtNGF G 64 = sampleExtNG G := by
  funext st n
  induction n generalizing st with
  | zero => rfl
  | succ n ih => simp only [sampleExtNGF, sampleExtNG, chSampleExtGF_64, ih]

theorem pcsBetasGF_64 (G : ByteOracleFn) : pcsBetasGF G 64 = pcsBetasG G := by
  funext input comms witnesses bits
  induction comms generalizing input witnesses with
  | nil => cases witnesses <;> rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest => simp only [pcsBetasGF, pcsBetasG, chSampleExtGF_64, ih]

theorem pcsFriVerifyGF_64 (G : ByteOracleFn) : pcsFriVerifyGF G 64 = pcsFriVerifyG G := by
  funext
  simp only [pcsFriVerifyGF, pcsFriTailG, pcsFriVerifyG, pow2NatSmall_eq_pow2NatExact,
    sampleExtNGF_64, pcsBetasGF_64]
  rfl

theorem pinnedFiatShamirGF_64 (G : ByteOracleFn) :
    pinnedFiatShamirGF G 64 = pinnedFiatShamirG G := by
  funext
  simp only [pinnedFiatShamirGF, pinnedFiatShamirG, chSampleExtGF_64]
  rfl

theorem batchChallengesGF_64 (G : ByteOracleFn) : batchChallengesGF G 64 = batchChallengesG G := by
  funext
  simp only [batchChallengesGF, batchChallengesG, pinnedFiatShamirGF_64, batchFiatShamirGF_64]
  rfl

theorem verifyShardWithFloorGF_64 (G : ByteOracleFn) :
    verifyShardWithFloorGF G 64 = verifyShardWithFloorG G := by
  funext
  simp only [verifyShardWithFloorGF, verifyShardWithFloorG, shardFiatShamirGF_64, pcsFriVerifyGF_64]
  rfl

theorem verifyShardsWithFloorGF_64 (G : ByteOracleFn) :
    verifyShardsWithFloorGF G 64 = verifyShardsWithFloorG G := by
  funext enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  induction headers generalizing proofs pinned shard acc with
  | nil => cases proofs <;> rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      simp only [verifyShardsWithFloorGF, verifyShardsWithFloorG, verifyShardWithFloorGF_64, ih]

theorem verifyBatchWithFloorGF_64 (G : ByteOracleFn) :
    verifyBatchWithFloorGF G 64 = verifyBatchWithFloorG G := by
  funext
  simp only [verifyBatchWithFloorGF, verifyBatchWithFloorG, batchChallengesGF_64,
    verifyShardsWithFloorGF_64]

theorem verifyRootBytesWithFloorGF_64 (G : ByteOracleFn) :
    verifyRootBytesWithFloorGF G 64 = verifyRootBytesWithFloorG G := by
  funext
  simp only [verifyRootBytesWithFloorGF, verifyRootBytesWithFloorG, verifyBatchWithFloorGF_64]

theorem verifyRootBytesGF_64 (G : ByteOracleFn) : verifyRootBytesGF G 64 = verifyRootBytesG G := by
  funext
  simp only [verifyRootBytesGF, verifyRootBytesG, verifyRootBytesWithFloorGF_64]

theorem verifyRootBytesWithFloorGF_keyedDigest_64 :
    verifyRootBytesWithFloorGF Cryptix.CertiFRI.P3.Encoding.keyedDigest 64 = verifyRootBytesWithFloor := by
  funext
  rw [verifyRootBytesWithFloorGF_64]
  exact verifyRootBytesWithFloorG_keyedDigest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem verifyRootBytesGF_keyedDigest_64 :
    verifyRootBytesGF Cryptix.CertiFRI.P3.Encoding.keyedDigest 64 = verifyRootBytes := by
  funext
  rw [verifyRootBytesGF_64]
  exact verifyRootBytesG_keyedDigest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem verifyBatchBytesCoreGF_64 (G : ByteOracleFn) :
    verifyBatchBytesCoreGF G 64 = verifyBatchBytesCoreG G := by
  funext
  simp only [verifyBatchBytesCoreGF, verifyBatchBytesCoreG, verifyBatchWithFloorGF_64]

theorem verifyMultiStarkProofWithFloorGF_64 (G : ByteOracleFn) :
    verifyMultiStarkProofWithFloorGF G 64 = verifyMultiStarkProofWithFloorG G := by
  funext
  simp only [verifyMultiStarkProofWithFloorGF, verifyMultiStarkProofWithFloorG,
    verifyBatchBytesCoreGF_64]

theorem verifyMultiStarkProofPureGF_64 (G : ByteOracleFn) :
    verifyMultiStarkProofPureGF G 64 = verifyMultiStarkProofPureG G := by
  funext
  simp only [verifyMultiStarkProofPureGF, verifyMultiStarkProofPureG,
    verifyMultiStarkProofWithFloorGF_64]

theorem aggrVerifyChildBytesGF_64 (G : ByteOracleFn) :
    aggrVerifyChildBytesGF G 64 = aggrVerifyChildBytesG G := by
  funext
  simp only [aggrVerifyChildBytesGF, aggrVerifyChildBytesG, verifyBatchBytesCoreGF_64]

/-! ## Section 4: Congruence Under `CompressWrapPureG.AgreeOnV6Batch` -/

theorem chSampleGlFuelGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    chSampleGlFuelGF G₁ fuel = chSampleGlFuelGF G₂ fuel := by
  funext st
  exact chSampleGlFuelG_congr hG fuel st

theorem chSampleGlGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    chSampleGlGF G₁ fuel = chSampleGlGF G₂ fuel := by
  funext st
  exact chSampleGlFuelG_congr hG fuel st

theorem chSampleExtGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    chSampleExtGF G₁ fuel = chSampleExtGF G₂ fuel := by
  funext st
  unfold chSampleExtGF
  simp only [chSampleGlGF_congr hG]

theorem batchFiatShamirGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    batchFiatShamirGF G₁ fuel = batchFiatShamirGF G₂ fuel := by
  funext
  unfold batchFiatShamirGF
  simp only [chSampleExtGF_congr hG]

theorem shardFiatShamirGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    shardFiatShamirGF G₁ fuel = shardFiatShamirGF G₂ fuel := by
  funext
  unfold shardFiatShamirGF
  simp only [chSampleExtGF_congr hG]

theorem sampleExtNGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    sampleExtNGF G₁ fuel = sampleExtNGF G₂ fuel := by
  funext st n
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    unfold sampleExtNGF
    simp only [chSampleExtGF_congr hG, ih]

theorem pcsBetasGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    pcsBetasGF G₁ fuel = pcsBetasGF G₂ fuel := by
  funext input comms witnesses bits
  induction comms generalizing input witnesses with
  | nil => cases witnesses <;> rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest =>
      unfold pcsBetasGF
      simp only [pcsCheckWitnessG_congr hG, chSampleExtGF_congr hG, ih]

theorem pcsFriTailG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) :
    pcsFriTailG G₁ = pcsFriTailG G₂ := by
  funext
  unfold pcsFriTailG
  simp only [pcsCheckWitnessG_congr hG, sampleQueryIndicesG_congr hG, mmcsVerifyMultiG_congr hG,
    verifyCommitMultiG_congr hG]

theorem pcsFriVerifyGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    pcsFriVerifyGF G₁ fuel = pcsFriVerifyGF G₂ fuel := by
  funext
  unfold pcsFriVerifyGF
  simp only [sampleExtNGF_congr hG, pcsBetasGF_congr hG, pcsFriTailG_congr hG]

theorem pinnedFiatShamirGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    pinnedFiatShamirGF G₁ fuel = pinnedFiatShamirGF G₂ fuel := by
  funext
  unfold pinnedFiatShamirGF
  simp only [chSampleExtGF_congr hG]

theorem batchChallengesGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    batchChallengesGF G₁ fuel = batchChallengesGF G₂ fuel := by
  funext
  unfold batchChallengesGF
  simp only [pinnedFiatShamirGF_congr hG, batchFiatShamirGF_congr hG]

theorem verifyShardWithFloorGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyShardWithFloorGF G₁ fuel = verifyShardWithFloorGF G₂ fuel := by
  funext
  unfold verifyShardWithFloorGF
  simp only [shardFiatShamirGF_congr hG, pcsFriVerifyGF_congr hG]

theorem verifyShardsWithFloorGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyShardsWithFloorGF G₁ fuel = verifyShardsWithFloorGF G₂ fuel := by
  funext enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  induction headers generalizing proofs pinned shard acc with
  | nil => cases proofs <;> rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      unfold verifyShardsWithFloorGF
      simp only [verifyShardWithFloorGF_congr hG, ih]

theorem verifyBatchWithFloorGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyBatchWithFloorGF G₁ fuel = verifyBatchWithFloorGF G₂ fuel := by
  funext
  unfold verifyBatchWithFloorGF
  simp only [batchChallengesGF_congr hG, verifyShardsWithFloorGF_congr hG]

theorem verifyRootBytesWithFloorGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyRootBytesWithFloorGF G₁ fuel = verifyRootBytesWithFloorGF G₂ fuel := by
  funext
  unfold verifyRootBytesWithFloorGF
  simp only [verifyBatchWithFloorGF_congr hG]

theorem verifyRootBytesGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂) (fuel : Nat) :
    verifyRootBytesGF G₁ fuel = verifyRootBytesGF G₂ fuel := by
  funext
  unfold verifyRootBytesGF
  simp only [verifyRootBytesWithFloorGF_congr hG]

theorem verifyBatchBytesCoreGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyBatchBytesCoreGF G₁ fuel = verifyBatchBytesCoreGF G₂ fuel := by
  funext
  unfold verifyBatchBytesCoreGF
  simp only [verifyBatchWithFloorGF_congr hG]

theorem verifyMultiStarkProofWithFloorGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyMultiStarkProofWithFloorGF G₁ fuel = verifyMultiStarkProofWithFloorGF G₂ fuel := by
  funext
  unfold verifyMultiStarkProofWithFloorGF
  simp only [verifyBatchBytesCoreGF_congr hG]

theorem verifyMultiStarkProofPureGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    verifyMultiStarkProofPureGF G₁ fuel = verifyMultiStarkProofPureGF G₂ fuel := by
  funext
  unfold verifyMultiStarkProofPureGF
  simp only [verifyMultiStarkProofWithFloorGF_congr hG]

theorem aggrVerifyChildBytesGF_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) :
    aggrVerifyChildBytesGF G₁ fuel = aggrVerifyChildBytesGF G₂ fuel := by
  funext
  unfold aggrVerifyChildBytesGF
  simp only [verifyBatchBytesCoreGF_congr hG]

/-! ## Section 5: Monotonicity in Sampler Fuel -/

private theorem ne_zero_of_not_beq {a : Nat} (h : ¬(a == 0) = true) : a ≠ 0 := by
  simpa using h

private theorem ne_zero_of_not_beq_or {a : Nat} {b : Bool} (h : ¬(a == 0 || b) = true) : a ≠ 0 := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact h.1

theorem chSampleGlGF_ok01 (G : ByteOracleFn) : ∀ (fuel : Nat) (st : ChallengerState),
    (chSampleGlGF G fuel st).ok = 0 ∨ (chSampleGlGF G fuel st).ok = 1
  | 0, _ => Or.inl rfl
  | fuel + 1, st => by
    unfold chSampleGlGF chSampleGlFuelG
    dsimp only
    split
    · exact Or.inr rfl
    · exact chSampleGlGF_ok01 G fuel _

theorem chSampleGlFuelGF_mono {G : ByteOracleFn} : ∀ {k k' : Nat} {st : ChallengerState}, k ≤ k' →
    (chSampleGlFuelGF G k st).ok ≠ 0 → chSampleGlFuelGF G k' st = chSampleGlFuelGF G k st
  | 0, _, _, _, hok => absurd rfl hok
  | k + 1, k', st, hle, hok => by
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    unfold chSampleGlFuelGF chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    by_cases hb : (glLtPBytes (chSample8G G st).word == 1) = true
    · simp only [hb, ↓reduceIte]
    · simp only [hb] at hok ⊢
      exact chSampleGlFuelGF_mono (k := k) (by omega) hok

theorem chSampleGlGF_mono {G : ByteOracleFn} {k k' : Nat} {st : ChallengerState} (hle : k ≤ k')
    (hok : (chSampleGlGF G k st).ok ≠ 0) : chSampleGlGF G k' st = chSampleGlGF G k st :=
  chSampleGlFuelGF_mono hle hok

theorem chSampleExtGF_mono {G : ByteOracleFn} {k k' : Nat} {st : ChallengerState} (hle : k ≤ k')
    (hok : (chSampleExtGF G k st).ok ≠ 0) : chSampleExtGF G k' st = chSampleExtGF G k st := by
  simp only [chSampleExtGF] at hok ⊢
  iterate 3 (split at hok; exact absurd rfl hok)
  rename_i h0 h1 h2
  rw [chSampleGlGF_mono hle (ne_zero_of_not_beq h0)]
  rw [chSampleGlGF_mono hle (ne_zero_of_not_beq h1)]
  rw [chSampleGlGF_mono hle (ne_zero_of_not_beq h2)]

theorem chSampleExtGF_of_ok {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (h0 : (chSampleGlGF G fuel st).ok = 1)
    (h1 : (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).ok = 1)
    (h2 : (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).ok = 1) :
    chSampleExtGF G fuel st =
      { ok := 1
        r0 := (chSampleGlGF G fuel st).raw
        r1 := (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).raw
        r2 := (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).raw
        val :=
          { c0 := (chSampleGlGF G fuel st).val
            c1 := (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).val
            c2 := (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).val }
        state := (chSampleGlGF G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state).state } := by
  simp only [chSampleExtGF, h0, h1, h2]
  rfl

theorem sampleExtNGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') :
    ∀ (n : Nat) (st : ChallengerState), (sampleExtNGF G k st n).ok ≠ 0 →
      sampleExtNGF G k' st n = sampleExtNGF G k st n
  | 0, _, _ => rfl
  | n + 1, st, hok => by
    simp only [sampleExtNGF] at hok ⊢
    split at hok
    · exact absurd rfl hok
    · rename_i h0
      rw [chSampleExtGF_mono hle (ne_zero_of_not_beq h0), sampleExtNGF_mono hle n _ hok]

theorem pcsBetasGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasGF G k input comms witnesses bits).ok ≠ 0 →
      pcsBetasGF G k' input comms witnesses bits = pcsBetasGF G k input comms witnesses bits
  | _, .nil, .nil, _, _ => rfl
  | _, .nil, .cons _ _, _, _ => rfl
  | _, .cons _ _, .nil, _, _ => rfl
  | input, .cons c rest, .cons w wrest, bits, hok => by
    simp only [pcsBetasGF] at hok ⊢
    iterate 2 (split at hok; exact absurd rfl hok)
    rename_i h1
    rw [chSampleExtGF_mono hle (ne_zero_of_not_beq h1),
      pcsBetasGF_mono hle _ rest wrest bits hok]

theorem pcsFriVerifyGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning : Nat}
    {z0 : ExtGl}
    (hok : pcsFriVerifyGF G k postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 ≠ 0) :
    pcsFriVerifyGF G k' postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 =
    pcsFriVerifyGF G k postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 := by
  cases prepOpt
  all_goals
    simp only [pcsFriVerifyGF] at hok ⊢
    iterate 8 (split at hok; exact absurd rfl hok)
    rename_i hcol hopen hbeta
    rw [sampleExtNGF_mono hle _ _ (ne_zero_of_not_beq hcol)]
    rw [sampleExtNGF_mono hle _ _ (ne_zero_of_not_beq hopen)]
    rw [pcsBetasGF_mono hle _ _ _ _ (ne_zero_of_not_beq hbeta)]

theorem batchFiatShamirGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') {tlimbs : U64List}
    {prep : DigestBytesList} {headers : ShardHeaderList} {messages : BatchMessageList}
    (hok : (batchFiatShamirGF G k tlimbs prep headers messages).ok ≠ 0) :
    batchFiatShamirGF G k' tlimbs prep headers messages =
      batchFiatShamirGF G k tlimbs prep headers messages := by
  simp only [batchFiatShamirGF] at hok ⊢
  iterate 2 (split at hok; exact absurd rfl hok)
  rename_i hl hf
  rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hl)]
  rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hf)]

theorem shardFiatShamirGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') {input : ByteList}
    {shard : Nat} {s2 q : DigestBytesList} {accs : ExtGlList}
    (hok : (shardFiatShamirGF G k input shard s2 q accs).ok ≠ 0) :
    shardFiatShamirGF G k' input shard s2 q accs =
      shardFiatShamirGF G k input shard s2 q accs := by
  simp only [shardFiatShamirGF] at hok ⊢
  iterate 2 (split at hok; exact absurd rfl hok)
  rename_i ha hz
  rw [chSampleExtGF_mono hle (ne_zero_of_not_beq ha)]
  rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hz)]

theorem pinnedFiatShamirGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') {tlimbs : U64List}
    {prep : DigestBytesList} {headers : ShardHeaderList} {messages : BatchMessageList}
    {pinned : OpenedRound}
    (hok : (pinnedFiatShamirGF G k tlimbs prep headers messages pinned).ok ≠ 0) :
    pinnedFiatShamirGF G k' tlimbs prep headers messages pinned =
      pinnedFiatShamirGF G k tlimbs prep headers messages pinned := by
  simp only [pinnedFiatShamirGF] at hok ⊢
  split at hok
  · exact absurd rfl hok
  rename_i hz
  rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hz)]
  generalize roundOnto pinned .nil = pins at hok ⊢
  cases pins
  all_goals
    simp only at hok ⊢
    iterate 2 (split at hok; exact absurd rfl hok)
    rename_i hl hf
    rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hl)]
    rw [chSampleExtGF_mono hle (ne_zero_of_not_beq hf)]

theorem batchChallengesGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') {sys : SysKey}
    {headers : ShardHeaderList} {messages : BatchMessageList} {pinned : OpenedRound}
    (hok : (batchChallengesGF G k sys headers messages pinned).ok ≠ 0) :
    batchChallengesGF G k' sys headers messages pinned =
      batchChallengesGF G k sys headers messages pinned := by
  simp only [batchChallengesGF] at hok ⊢
  by_cases hp : (sys.params.pinning == 1) = true
  · simp only [hp, ↓reduceIte] at hok ⊢
    by_cases hs : (pinsOk sys.circuits sys.prepIndices headers pinned == 0) = true
    · simp only [hs, ↓reduceIte] at hok
      exact absurd rfl hok
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      rw [pinnedFiatShamirGF_mono hle hok]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases pinned with
    | cons _ _ => rfl
    | nil =>
      simp only at hok ⊢
      rw [batchFiatShamirGF_mono hle hok]

theorem verifyShardWithFloorGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {sys : SysKey} {header : ShardHeader} {shard : Nat} {proof : ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorGF G k enforceFloor sys header shard proof input lch fch z0 pins).ok
      ≠ 0) :
    verifyShardWithFloorGF G k' enforceFloor sys header shard proof input lch fch z0 pins =
      verifyShardWithFloorGF G k enforceFloor sys header shard proof input lch fch z0 pins := by
  simp only [verifyShardWithFloorGF] at hok ⊢
  by_cases hfs : (shardFiatShamirGF G k input shard proof.commitments.stage2
      proof.commitments.quotient proof.intermediateAccs).ok = 0
  · exfalso
    apply hok
    simp only [hfs, beq_self_eq_true, Bool.true_or, ↓reduceIte, ite_self]
  rw [shardFiatShamirGF_mono hle hfs]
  by_cases hp : pcsFriVerifyGF G k
      (shardFiatShamirGF G k input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).postZetaInput
      (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
        (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices pins proof.stage1Opened
        proof.preprocessedOpened).stage1
      proof.stage2Opened proof.quotientOpened
      (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
        (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices pins proof.stage1Opened
        proof.preprocessedOpened).prepOpt
      proof.openingProof proof.commitments.stage1 proof.commitments.stage2
      proof.commitments.quotient (optCommitCap sys.prepCommit)
      (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
      (shardFiatShamirGF G k input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits sys.params.pinning
      z0 = 0
  · exfalso
    apply hok
    simp only [hp, beq_self_eq_true, ↓reduceIte, ite_self]
  rw [pcsFriVerifyGF_mono hle hp]

theorem verifyShardsWithFloorGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {sys : SysKey} :
    ∀ {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound} {shard : Nat}
      {input : ByteList} {lch fch z0 acc : ExtGl},
      (verifyShardsWithFloorGF G k enforceFloor sys headers proofs pinned shard input lch fch z0
        acc).ok ≠ 0 →
      verifyShardsWithFloorGF G k' enforceFloor sys headers proofs pinned shard input lch fch z0 acc =
        verifyShardsWithFloorGF G k enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  | .nil, .nil, _, _, _, _, _, _, _, _ => rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _, _ => rfl
  | .cons _ _, .nil, _, _, _, _, _, _, _, _ => rfl
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    simp only [verifyShardsWithFloorGF] at hok ⊢
    split at hok
    · exact absurd rfl hok
    rename_i hr
    rw [verifyShardWithFloorGF_mono hle (ne_zero_of_not_beq hr)]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    exact verifyShardsWithFloorGF_mono hle hok

private theorem ite_batch_ne_zero {c : Prop} [Decidable c] {a : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else a).ok ≠ 0) :
    ¬ c ∧ a.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem verifyBatchWithFloorGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {sys : SysKey} {batch : BatchProof}
    (hok : (verifyBatchWithFloorGF G k enforceFloor sys batch).ok ≠ 0) :
    verifyBatchWithFloorGF G k' enforceFloor sys batch =
      verifyBatchWithFloorGF G k enforceFloor sys batch := by
  unfold verifyBatchWithFloorGF at hok ⊢
  dsimp +zetaHave only at hok ⊢
  obtain ⟨h1, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h2, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h3, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h4, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h5, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h6, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h7, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h8, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h9, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h10, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hbc, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hm, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hsh, _⟩ := ite_batch_ne_zero hok
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [batchChallengesGF_mono hle (ne_zero_of_not_beq hbc)]
  simp only [hbc, hm]
  rw [verifyShardsWithFloorGF_mono hle (ne_zero_of_not_beq_or hsh)]

private theorem ite_nat_ne_zero {c : Prop} [Decidable c] {a : Nat}
    (h : (if c then (0 : Nat) else a) ≠ 0) : ¬ c ∧ a ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem verifyRootBytesWithFloorGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {r0 r1 r2 r3 r4 r5 r6 r7 : Nat} {s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyRootBytesWithFloorGF G k enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes ≠ 0) :
    verifyRootBytesWithFloorGF G k' enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
    verifyRootBytesWithFloorGF G k enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes := by
  unfold verifyRootBytesWithFloorGF at hok ⊢
  dsimp +zetaHave only at hok ⊢
  obtain ⟨h1, hok⟩ := ite_nat_ne_zero hok
  obtain ⟨h2, hok⟩ := ite_nat_ne_zero hok
  obtain ⟨h3, hok⟩ := ite_nat_ne_zero hok
  obtain ⟨h4, hok⟩ := ite_nat_ne_zero hok
  obtain ⟨h5, hok⟩ := ite_nat_ne_zero hok
  obtain ⟨h6, _⟩ := ite_nat_ne_zero hok
  simp only [h1, h2, h3, h4, h5]
  rw [verifyBatchWithFloorGF_mono hle (ne_zero_of_not_beq h6)]

theorem verifyRootBytesGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {r0 r1 r2 r3 r4 r5 r6 r7 : Nat} {s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyRootBytesGF G k r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes ≠ 0) :
    verifyRootBytesGF G k' r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
    verifyRootBytesGF G k r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes :=
  verifyRootBytesWithFloorGF_mono hle hok

theorem verifyBatchBytesCoreGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyBatchBytesCoreGF G k enforceFloor keyBytes claimsBytes proofBytes ≠ 0) :
    verifyBatchBytesCoreGF G k' enforceFloor keyBytes claimsBytes proofBytes =
      verifyBatchBytesCoreGF G k enforceFloor keyBytes claimsBytes proofBytes := by
  simp only [verifyBatchBytesCoreGF] at hok ⊢
  repeat' (split at hok <;> (try exact absurd rfl hok))
  rw [verifyBatchWithFloorGF_mono hle
      (ne_zero_of_not_beq ‹¬((verifyBatchWithFloorGF G k _ _ _).ok == 0) = true›)]

theorem verifyMultiStarkProofWithFloorGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {enforceFloor : Nat} {systemDigest claimsDigest : Digest32Words}
    {sysBytes claimsBytes proofBytes : ByteList}
    (hok : verifyMultiStarkProofWithFloorGF G k enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes ≠ 0) :
    verifyMultiStarkProofWithFloorGF G k' enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes =
    verifyMultiStarkProofWithFloorGF G k enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes := by
  simp only [verifyMultiStarkProofWithFloorGF] at hok ⊢
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0) = true
  · simp only [h1, ↓reduceIte] at hok
    exact absurd rfl hok
  by_cases h2 : (digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0)
      = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok
    exact absurd rfl hok
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rw [verifyBatchBytesCoreGF_mono hle hok]

theorem verifyMultiStarkProofPureGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k')
    {systemDigest claimsDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hok : verifyMultiStarkProofPureGF G k systemDigest claimsDigest sysBytes claimsBytes proofBytes
      ≠ 0) :
    verifyMultiStarkProofPureGF G k' systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofPureGF G k systemDigest claimsDigest sysBytes claimsBytes proofBytes :=
  verifyMultiStarkProofWithFloorGF_mono hle hok

theorem aggrVerifyChildBytesGF_mono {G : ByteOracleFn} {k k' : Nat} (hle : k ≤ k') {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hok : aggrVerifyChildBytesGF G k kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes
      ≠ 0) :
    aggrVerifyChildBytesGF G k' kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes =
      aggrVerifyChildBytesGF G k kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes := by
  simp only [aggrVerifyChildBytesGF] at hok ⊢
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes sysBytes))
      (if kind == 0 then ixvmVkDigest else selfVkDigest) == 0) = true
  · simp only [h1, ↓reduceIte] at hok
    exact absurd rfl hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rw [verifyBatchBytesCoreGF_mono hle hok]

/-! ## Section 6: Equality with `CompressWrapPureG` for Fuel `≤ 64` -/

theorem chSampleGlGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hle : fuel ≤ 64) (hok : (chSampleGlGF G fuel st).ok ≠ 0) :
    chSampleGlG G st = chSampleGlGF G fuel st :=
  chSampleGlGF_64 G ▸ chSampleGlGF_mono hle hok

theorem chSampleExtGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hle : fuel ≤ 64) (hok : (chSampleExtGF G fuel st).ok ≠ 0) :
    chSampleExtG G st = chSampleExtGF G fuel st :=
  chSampleExtGF_64 G ▸ chSampleExtGF_mono hle hok

theorem sampleExtNGF_eq_pureG_of_le {G : ByteOracleFn} {fuel n : Nat} {st : ChallengerState}
    (hle : fuel ≤ 64) (hok : (sampleExtNGF G fuel st n).ok ≠ 0) :
    sampleExtNG G st n = sampleExtNGF G fuel st n :=
  sampleExtNGF_64 G ▸ sampleExtNGF_mono hle n st hok

theorem pcsBetasGF_eq_pureG_of_le {G : ByteOracleFn} {fuel bits : Nat} {input : ByteList}
    {comms : MerkleCapList} {witnesses : U64List}
    (hle : fuel ≤ 64) (hok : (pcsBetasGF G fuel input comms witnesses bits).ok ≠ 0) :
    pcsBetasG G input comms witnesses bits = pcsBetasGF G fuel input comms witnesses bits :=
  pcsBetasGF_64 G ▸ pcsBetasGF_mono hle input comms witnesses bits hok

theorem pcsFriVerifyGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning : Nat}
    {z0 : ExtGl} (hle : fuel ≤ 64)
    (hok : pcsFriVerifyGF G fuel postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 ≠ 0) :
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 =
    pcsFriVerifyGF G fuel postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 :=
  pcsFriVerifyGF_64 G ▸ pcsFriVerifyGF_mono hle hok

theorem batchChallengesGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat} {sys : SysKey}
    {headers : ShardHeaderList} {messages : BatchMessageList} {pinned : OpenedRound}
    (hle : fuel ≤ 64) (hok : (batchChallengesGF G fuel sys headers messages pinned).ok ≠ 0) :
    batchChallengesG G sys headers messages pinned =
      batchChallengesGF G fuel sys headers messages pinned :=
  batchChallengesGF_64 G ▸ batchChallengesGF_mono hle hok

theorem verifyShardWithFloorGF_eq_pureG_of_le {G : ByteOracleFn} {fuel enforceFloor shard : Nat}
    {sys : SysKey} {header : ShardHeader} {proof : ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList} (hle : fuel ≤ 64)
    (hok : (verifyShardWithFloorGF G fuel enforceFloor sys header shard proof input lch fch z0
      pins).ok ≠ 0) :
    verifyShardWithFloorG G enforceFloor sys header shard proof input lch fch z0 pins =
      verifyShardWithFloorGF G fuel enforceFloor sys header shard proof input lch fch z0 pins :=
  verifyShardWithFloorGF_64 G ▸ verifyShardWithFloorGF_mono hle hok

theorem verifyShardsWithFloorGF_eq_pureG_of_le {G : ByteOracleFn} {fuel enforceFloor shard : Nat}
    {sys : SysKey} {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound}
    {input : ByteList} {lch fch z0 acc : ExtGl} (hle : fuel ≤ 64)
    (hok : (verifyShardsWithFloorGF G fuel enforceFloor sys headers proofs pinned shard input lch
      fch z0 acc).ok ≠ 0) :
    verifyShardsWithFloorG G enforceFloor sys headers proofs pinned shard input lch fch z0 acc =
      verifyShardsWithFloorGF G fuel enforceFloor sys headers proofs pinned shard input lch fch z0
        acc :=
  verifyShardsWithFloorGF_64 G ▸ verifyShardsWithFloorGF_mono hle hok

theorem verifyBatchWithFloorGF_eq_pureG_of_le {G : ByteOracleFn} {fuel enforceFloor : Nat}
    {sys : SysKey} {batch : BatchProof} (hle : fuel ≤ 64)
    (hok : (verifyBatchWithFloorGF G fuel enforceFloor sys batch).ok ≠ 0) :
    verifyBatchWithFloorG G enforceFloor sys batch =
      verifyBatchWithFloorGF G fuel enforceFloor sys batch :=
  verifyBatchWithFloorGF_64 G ▸ verifyBatchWithFloorGF_mono hle hok

theorem verifyRootBytesWithFloorGF_eq_pureG_of_le {G : ByteOracleFn} {fuel enforceFloor : Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList} (hle : fuel ≤ 64)
    (hok : verifyRootBytesWithFloorGF G fuel enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes ≠ 0) :
    verifyRootBytesWithFloorG G enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
    verifyRootBytesWithFloorGF G fuel enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes :=
  verifyRootBytesWithFloorGF_64 G ▸ verifyRootBytesWithFloorGF_mono hle hok

theorem verifyRootBytesGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList} (hle : fuel ≤ 64)
    (hok : verifyRootBytesGF G fuel r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes ≠ 0) :
    verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
    verifyRootBytesGF G fuel r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes :=
  verifyRootBytesGF_64 G ▸ verifyRootBytesGF_mono hle hok

theorem verifyBatchBytesCoreGF_eq_pureG_of_le {G : ByteOracleFn} {fuel enforceFloor : Nat}
    {keyBytes claimsBytes proofBytes : ByteList} (hle : fuel ≤ 64)
    (hok : verifyBatchBytesCoreGF G fuel enforceFloor keyBytes claimsBytes proofBytes ≠ 0) :
    verifyBatchBytesCoreG G enforceFloor keyBytes claimsBytes proofBytes =
      verifyBatchBytesCoreGF G fuel enforceFloor keyBytes claimsBytes proofBytes :=
  verifyBatchBytesCoreGF_64 G ▸ verifyBatchBytesCoreGF_mono hle hok

theorem verifyMultiStarkProofWithFloorGF_eq_pureG_of_le {G : ByteOracleFn}
    {fuel enforceFloor : Nat} {systemDigest claimsDigest : Digest32Words}
    {sysBytes claimsBytes proofBytes : ByteList} (hle : fuel ≤ 64)
    (hok : verifyMultiStarkProofWithFloorGF G fuel enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes ≠ 0) :
    verifyMultiStarkProofWithFloorG G enforceFloor systemDigest claimsDigest sysBytes claimsBytes
      proofBytes =
    verifyMultiStarkProofWithFloorGF G fuel enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes :=
  verifyMultiStarkProofWithFloorGF_64 G ▸ verifyMultiStarkProofWithFloorGF_mono hle hok

theorem verifyMultiStarkProofPureGF_eq_pureG_of_le {G : ByteOracleFn} {fuel : Nat}
    {systemDigest claimsDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hle : fuel ≤ 64)
    (hok : verifyMultiStarkProofPureGF G fuel systemDigest claimsDigest sysBytes claimsBytes
      proofBytes ≠ 0) :
    verifyMultiStarkProofPureG G systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofPureGF G fuel systemDigest claimsDigest sysBytes claimsBytes proofBytes :=
  verifyMultiStarkProofPureGF_64 G ▸ verifyMultiStarkProofPureGF_mono hle hok

theorem aggrVerifyChildBytesGF_eq_pureG_of_le {G : ByteOracleFn} {fuel kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hle : fuel ≤ 64)
    (hok : aggrVerifyChildBytesGF G fuel kind ixvmVkDigest selfVkDigest sysBytes claimsBytes
      proofBytes ≠ 0) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes =
      aggrVerifyChildBytesGF G fuel kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes :=
  aggrVerifyChildBytesGF_64 G ▸ aggrVerifyChildBytesGF_mono hle hok

theorem aggrVerifyChildBytesGF_eq_one_of_le {G : ByteOracleFn} {k k' kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hle : k ≤ k')
    (h1 : aggrVerifyChildBytesGF G k kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes = 1) :
    aggrVerifyChildBytesGF G k' kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes = 1 := by
  rw [aggrVerifyChildBytesGF_mono hle (by omega), h1]

/-! ## Section 7: Axiom Audits -/

/-- info: 'Refine.LenientG.aggrVerifyChildBytesGF_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.LenientG.aggrVerifyChildBytesGF_keyedDigest

/-- info: 'Refine.LenientG.aggrVerifyChildBytesGF_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.LenientG.aggrVerifyChildBytesGF_64

/-- info: 'Refine.LenientG.aggrVerifyChildBytesGF_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.LenientG.aggrVerifyChildBytesGF_congr

/-- info: 'Refine.LenientG.aggrVerifyChildBytesGF_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.LenientG.aggrVerifyChildBytesGF_mono

/-- info: 'Refine.LenientG.aggrVerifyChildBytesGF_eq_pureG_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.LenientG.aggrVerifyChildBytesGF_eq_pureG_of_le

end Refine.LenientG

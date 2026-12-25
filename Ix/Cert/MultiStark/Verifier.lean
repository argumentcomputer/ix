import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.Wire
import Ix.Cert.MultiStark.Transcript
import Ix.Cert.MultiStark.Air
import Ix.Cert.MultiStark.Preamble
import Ix.Cert.MultiStark.PinnedVerifier
import Cryptix.CertiFRI.P3.DomainSep
import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiFRI.TensorBatching
import Cryptix.CertiFRI.Verifier

/-! # Executable Out-of-Circuit Certified Protocol `v6` Multi-STARK Verifier (`Ix.Cert.MultiStark.Verifier`)

Mathlib-free executable verifier for `multi-stark` Protocol `v6` (`310c5a3f`, `Fp^3`,
`FriBatching::Tensor`, native BLAKE3 `derive_key` domain separation) batch proofs built
directly on `Cryptix.CertiFRI.Fri.{shapeOk, inputChecks, commitChecks, foldChain, tensorOpeningTerm}`
and `Cryptix.CertiFRI.P3.{prunedMmcs, baseHasherSep, ext3HasherSep}`.

Entrypoints:
- `verifyFriTensorWith`: tensor-batched FRI verification (`FriBatching::Tensor`).
- `verifyShard`: verifies one shard proof under the shared batch challenger and `(β, γ)`,
  returning the shard's LogUp residual (`intermediateAccumulators.back!`).
- `verifyBatch`: verifies a full `BatchProof` against `StarkSystem`, checking preamble
  bounds, `MEMSEG` closure pairs, every shard's AIR/LogUp OOD & FRI opening proof,
  global LogUp vanishing (`total == 0`), and returning the concatenated batch claims.
- `verifyBatchBytes`: end-to-end byte verifier `(vkBytes, claimsBytes, proofBytes) → Bool`.
  Keys without stage-1 pinning go through `verifyBatch` and the unpinned shard rule
  (`unpinnedShardsOk`: one shard unless `128` unique-decoding bits and the key's lookup rounds
  hold at `2^16` shards); keys with it through CertiFRI's pinned byte verifier
  (`Ix.Cert.MultiStark.PinnedVerifier`).
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-- Extract the indices of active circuits in canonical order. -/
def activeCircuitIndices (active : Array Bool) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:active.size] do
    if active[i]?.getD false then out := out.push i
  return out

/-- Flatten an `OpenedRound` (`[matrix][point][col]`) into the linear `values` array
expected by `Cryptix.CertiFRI.Fri` and observed into the PCS transcript. -/
private def pushOpenedRound (vals : Array EF) (round : OpenedRound) : Array EF :=
  round.foldl (init := vals) fun acc mat =>
    mat.foldl (init := acc) fun acc' pt =>
      pt.foldl (init := acc') fun acc'' v => acc''.push v

/-- Annotate each `PointRef` in `Fri.pointRefs logBlowup shape` with its `pointIdx`
and starting `valueOffset` in the flat `values` array. -/
private def pointRefEntries (logBlowup : Nat) (shape : Fri.ClaimShape) :
    List (Fri.PointRef × Nat × Nat) := Id.run do
  let mut out : List (Fri.PointRef × Nat × Nat) := []
  let mut ptIdx : Nat := 0
  let mut valOff : Nat := 0
  for p in Fri.pointRefs logBlowup shape do
    out := out ++ [(p, ptIdx, valOff)]
    ptIdx := ptIdx + 1
    valOff := valOff + p.width
  return out

/-- Reduced opening for one height level under `FriBatching::Tensor`, accumulating
`openWeights[oIdx] * tensorColAcc colWeights claimed opened * (z - x)⁻¹` in canonical
`pointRefs` order (`Pcs.lean:442-498`, `Cryptix.CertiFRI.Fri.tensorOpeningTerm`). -/
private def reducedOpeningTensorLevel (sched : Fri.TensorSchedule EF) (x : EF)
    (points values : Array EF) (rows : Array (Array (Array F)))
    (levelPts : List (Fri.PointRef × Nat × Nat)) : EF :=
  (levelPts.zipIdx).foldl (init := 0) fun acc ((p, pointIdx, valOff), oIdx) =>
    let z := points.getD pointIdx 0
    let claimed := values.extract valOff (valOff + p.width)
    let opened := (rows.getD p.batch #[]).getD p.matrix #[]
    let openW := sched.openWeights.getD oIdx 0
    acc + Fri.tensorOpeningTerm sched.colWeights openW z x claimed opened

/-- Per-query checks under `FriBatching::Tensor` (parity with `Cryptix.CertiFRI.Fri.checkQuery`
and `Pcs.lean:667-689`). -/
private def checkQueryTensor (params : FriParams) (shape : Fri.ClaimShape)
    (levelPts : Nat → List (Fri.PointRef × Nat × Nat))
    (points values : Array EF)
    (proof : FriProof F EF D (PrunedPaths D) (PrunedPaths D))
    (ch : TensorFriChallenges EF) (t index : Nat) : Fri.QueryResult EF :=
  let n := Fri.logMaxHeight params.logBlowup shape
  let rounds := Fri.numRounds params shape
  let rows := Fri.queryRows proof t
  let ros := Array.ofFn (n := rounds + 1) fun j =>
    reducedOpeningTensorLevel ch.schedule
      (Fri.cosetPoint (F := F) n j.val (index >>> j.val))
      points values rows (levelPts j.val)
  let chain := Fri.foldChain (F := F) n ros (fun i => Fri.sibling proof i t) ch.betas index rounds
  let distinct := (Fri.pointRefs params.logBlowup shape).zipIdx.all fun (p, pointIdx) =>
    !(points.getD pointIdx 0 -
      Fri.cosetPoint (F := F) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0)
  let constOk := params.logFinalPolyLen != 0 || ros.getD rounds 0 == 0
  let finalOk := chain.1 ==
    Cryptix.CertiFRI.horner proof.finalPoly
      (ExtensionOps.embed (Fri.domainPoint (F := F) n rounds (index >>> rounds)))
  { ok := distinct && constOk && finalOk, rows := chain.2 }

/-- Full `FriBatching::Tensor` FRI verification given pre-derived `TensorFriChallenges`,
reusing `Cryptix.CertiFRI.Fri.{inputChecks, commitChecks, foldChain}` with domain-separated
`prunedMmcs` (`baseHasherSep .v6Batch`, `ext3HasherSep .v6Batch`). -/
def verifyFriTensorWith (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (params : FriParams) (shape : Fri.ClaimShape) (commitments : Array D)
    (points values : Array EF)
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (ch : TensorFriChallenges EF) : Bool :=
  let n := Fri.logMaxHeight params.logBlowup shape
  let rounds := Fri.numRounds params shape
  let entries := pointRefEntries params.logBlowup shape
  let levelArr := Array.ofFn (n := rounds + 1) fun j =>
    entries.filter fun (p, _, _) => p.logHeight + j.val == n
  let results := Array.ofFn (n := params.numQueries) fun t =>
    let idx := ch.indices.getD t.val 0
    let rows := Fri.queryRows proof t.val
    let ros := Array.ofFn (n := rounds + 1) fun j =>
      reducedOpeningTensorLevel ch.schedule
        (Fri.cosetPoint (F := F) n j.val (idx >>> j.val))
        points values rows (levelArr.getD j.val [])
    let chain := Fri.foldChain (F := F) n ros (fun i => Fri.sibling proof i t.val) ch.betas idx rounds
    let distinct := (Fri.pointRefs params.logBlowup shape).zipIdx.all fun (p, pointIdx) =>
      !(points.getD pointIdx 0 -
        Fri.cosetPoint (F := F) n (n - p.logHeight) (idx >>> (n - p.logHeight)) == 0)
    let constOk := params.logFinalPolyLen != 0 || ros.getD rounds 0 == 0
    let finalOk := chain.1 ==
      Cryptix.CertiFRI.horner proof.finalPoly
        (ExtensionOps.embed (Fri.domainPoint (F := F) n rounds (idx >>> rounds)))
    ({ ok := distinct && constOk && finalOk, rows := chain.2 } : Fri.QueryResult EF)
  ch.powOk && ch.indices.size == params.numQueries
    && (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ n))
    && Fri.inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices
    && results.all (·.ok)
    && Fri.commitChecks friMmcs params.numQueries n rounds proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices (results.map (·.rows))

/-- Build the `ClaimShape`, `commitments`, `points`, and `values` arrays matching
`multi-stark/src/verifier.rs` (`stage1`, `stage2`, `quotient`, optional `preprocessed`).
All array accesses are bounds-checked via `arr[i]?` (no panicking `[i]!`).
When `allowInactivePrep = false` (production default), inactive preprocessed circuits are
rejected (matching `StarkVerifier.lean` and `batch.rs`). -/
def buildPcsInputsWithOpts? (sys : StarkSystem) (activeIndices : Array Nat) (proof : ShardProof)
    (zeta : EF) (allowInactivePrep : Bool := false) :
    Option (Fri.ClaimShape × Array D × Array EF × Array EF) := do
  let numActive := activeIndices.size
  if proof.active.size != sys.circuits.size
      || sys.preprocessedIndices.size != sys.circuits.size then
    none
  if proof.stage1OpenedValues.size != numActive
      || proof.stage2OpenedValues.size != numActive
      || proof.quotientOpenedValues.size != numActive
      || proof.logDegrees.size != numActive then
    none
  if proof.commitments.stage1Trace.size != 1
      || proof.commitments.stage2Trace.size != 1
      || proof.commitments.quotientChunks.size != 1 then
    none

  let mut s1Shape : List Fri.MatrixShape := []
  let mut s2Shape : List Fri.MatrixShape := []
  let mut qShape : List Fri.MatrixShape := []
  let mut points : Array EF := #[]

  -- Round 0: Stage 1 (each active circuit opened at [ζ, ζ·g])
  for pos in [0:numActive] do
    let ci ← activeIndices[pos]?
    let c ← sys.circuits[ci]?
    let ld ← proof.logDegrees[pos]?
    let g : F := TwoAdicOps.twoAdicGenerator ld
    let zetaNext := zeta.mul (GoldilocksExt3.embed g)
    let pts ← proof.stage1OpenedValues[pos]?
    if pts.size != 2 then none
    let p0 ← pts[0]?
    let p1 ← pts[1]?
    if p0.size != c.mainWidth || p1.size != c.mainWidth then none
    s1Shape := s1Shape ++ [{ logDegree := ld, width := c.mainWidth, numPoints := 2 }]
    points := points.push zeta |>.push zetaNext

  -- Round 1: Stage 2 (each active circuit opened at [ζ, ζ·g])
  for pos in [0:numActive] do
    let ci ← activeIndices[pos]?
    let c ← sys.circuits[ci]?
    let ld ← proof.logDegrees[pos]?
    let g : F := TwoAdicOps.twoAdicGenerator ld
    let zetaNext := zeta.mul (GoldilocksExt3.embed g)
    let pts ← proof.stage2OpenedValues[pos]?
    if pts.size != 2 then none
    let p0 ← pts[0]?
    let p1 ← pts[1]?
    if p0.size != c.stage2Width || p1.size != c.stage2Width then none
    s2Shape := s2Shape ++ [{ logDegree := ld, width := c.stage2Width, numPoints := 2 }]
    points := points.push zeta |>.push zetaNext

  -- Round 2: Quotient chunks (each active circuit opened at [ζ], width = 3 * quotientDegree for Fp^3)
  for pos in [0:numActive] do
    let ci ← activeIndices[pos]?
    let c ← sys.circuits[ci]?
    let ld ← proof.logDegrees[pos]?
    let qWidth := 3 * c.quotientDegree
    let pts ← proof.quotientOpenedValues[pos]?
    if pts.size != 1 then none
    let p0 ← pts[0]?
    if p0.size != qWidth then none
    qShape := qShape ++ [{ logDegree := ld, width := qWidth, numPoints := 1 }]
    points := points.push zeta

  let s1Root ← proof.commitments.stage1Trace[0]?
  let s2Root ← proof.commitments.stage2Trace[0]?
  let qRoot ← proof.commitments.quotientChunks[0]?
  let mut shape : Fri.ClaimShape := [s1Shape, s2Shape, qShape]
  let mut commits : Array D := #[s1Root, s2Root, qRoot]
  let mut values : Array EF := #[]
  values := pushOpenedRound values proof.stage1OpenedValues
  values := pushOpenedRound values proof.stage2OpenedValues
  values := pushOpenedRound values proof.quotientOpenedValues

  -- Round 3 (optional): Preprocessed traces in canonical slot order
  match sys.preprocessedCommit, proof.preprocessedOpenedValues with
  | none, none => pure ()
  | some prepCap, some prepOpened =>
    if prepCap.size != 1 then none
    let prepRoot ← prepCap[0]?
    let mut activePos : Array (Option Nat) := Array.replicate sys.circuits.size none
    for pos in [0:numActive] do
      let ci ← activeIndices[pos]?
      if ci ≥ activePos.size then none
      activePos := activePos.setIfInBounds ci (some pos)
    let mut prepShape : List Fri.MatrixShape := []
    let mut expectedSlot := 0
    for ci in [0:sys.circuits.size] do
      let slotOpt ← sys.preprocessedIndices[ci]?
      if let some slot := slotOpt then
        if slot != expectedSlot then none
        expectedSlot := expectedSlot + 1
        let c ← sys.circuits[ci]?
        if c.preprocessedHeight == 0 then none
        let prepLogDeg := Nat.log2 c.preprocessedHeight
        if (1 <<< prepLogDeg) != c.preprocessedHeight then none
        let pts ← prepOpened[slot]?
        let posOpt ← activePos[ci]?
        match posOpt with
        | some pos =>
          let ld ← proof.logDegrees[pos]?
          if ld != prepLogDeg then none
          if pts.size != 2 then none
          let p0 ← pts[0]?
          let p1 ← pts[1]?
          if p0.size != c.preprocessedWidth || p1.size != c.preprocessedWidth then none
          let g : F := TwoAdicOps.twoAdicGenerator ld
          let zetaNext := zeta.mul (GoldilocksExt3.embed g)
          prepShape := prepShape ++ [{ logDegree := ld, width := c.preprocessedWidth, numPoints := 2 }]
          points := points.push zeta |>.push zetaNext
        | none =>
          if !allowInactivePrep then none
          if pts.size != 1 then none
          let p0 ← pts[0]?
          if p0.size != c.preprocessedWidth then none
          prepShape := prepShape ++ [{ logDegree := prepLogDeg, width := c.preprocessedWidth, numPoints := 1 }]
          points := points.push zeta
    if prepOpened.size != expectedSlot then none
    shape := shape ++ [prepShape]
    commits := commits.push prepRoot
    values := pushOpenedRound values prepOpened
  | _, _ => none

  pure (shape, commits, points, values)

/-- Production PCS input builder (strictly rejecting inactive preprocessed circuits). -/
def buildPcsInputs? (sys : StarkSystem) (activeIndices : Array Nat) (proof : ShardProof)
    (zeta : EF) : Option (Fri.ClaimShape × Array D × Array EF × Array EF) :=
  buildPcsInputsWithOpts? sys activeIndices proof zeta false

/-- Verify one shard of a Protocol `v6` batch proof under the shared batch challenger state
and `(β, γ)`. Returns the shard's final LogUp residual accumulator on acceptance.
When `allowInactivePrep = false` (production default), inactive preprocessed circuits are rejected. -/
def verifyShardWithOpts (sys : StarkSystem) (header : ShardHeader) (shardIdx : Nat)
    (proof : ShardProof) (batchState : ChallengerState) (beta gamma : EF)
    (allowInactivePrep : Bool := false) : Option EF := do
  if header.active != proof.active
      || header.stage1Trace != proof.commitments.stage1Trace
      || header.logDegrees != proof.logDegrees then
    none
  let activeIndices := activeCircuitIndices proof.active
  let numActive := activeIndices.size
  if numActive == 0 || proof.intermediateAccumulators.size != numActive then none

  -- Per-shard Fiat–Shamir (`α_air`, `ζ`)
  let (alphaAir, zeta, postZeta) ← shardAirChallenges batchState shardIdx proof
  if zeta == GoldilocksExt3.zero then none

  -- Build PCS inputs and run `verifyFriTensorWith` with `v6Batch` domain-separated `prunedMmcs`
  let (shape, commits, points, values) ←
    buildPcsInputsWithOpts? sys activeIndices proof zeta allowInactivePrep
  let friParams := sys.params.toFriParams
  if !Fri.shapeOk (F := F) friParams shape commits points values proof.openingProof then none
  let friCh ← shardFriChallenges postZeta friParams shape values proof.openingProof
  let inputMmcs := prunedMmcs (baseHasherSep .v6Batch)
  let friMmcs := prunedMmcs (ext3HasherSep .v6Batch)
  if !verifyFriTensorWith inputMmcs friMmcs friParams shape commits points values proof.openingProof friCh then
    none

  -- OOD AIR + LogUp constraint verification across all active circuits (all accesses bounds-checked)
  let mut accPrev ← claimsAccumulator? beta gamma header.claims
  for pos in [0:numActive] do
    let ci ← activeIndices[pos]?
    let c ← sys.circuits[ci]?
    let ld ← proof.logDegrees[pos]?
    let accNext ← proof.intermediateAccumulators[pos]?
    let s1 ← proof.stage1OpenedValues[pos]?
    let s1Cur ← s1[0]?
    let s1Next ← s1[1]?
    let s2 ← proof.stage2OpenedValues[pos]?
    let s2Cur ← s2[0]?
    let s2Next ← s2[1]?
    let qPts ← proof.quotientOpenedValues[pos]?
    let qRow ← qPts[0]?
    let prepSlot ← sys.preprocessedIndices[ci]?
    let (prepCur, prepNext) ← match prepSlot, proof.preprocessedOpenedValues with
      | some slot, some prepOpened =>
        let pts ← prepOpened[slot]?
        let p0 ← pts[0]?
        let p1 ← pts[1]?
        pure (p0, p1)
      | none, _ => pure (#[], #[])
      | some _, none => none
    if !checkCircuitOod c ld prepCur prepNext s1Cur s1Next s2Cur s2Next qRow
        beta gamma accPrev accNext alphaAir zeta then
      none
    accPrev := accNext

  pure accPrev

/-- Production single-shard verifier (strictly rejecting inactive preprocessed circuits). -/
def verifyShard (sys : StarkSystem) (header : ShardHeader) (shardIdx : Nat)
    (proof : ShardProof) (batchState : ChallengerState) (beta gamma : EF) : Option EF :=
  verifyShardWithOpts sys header shardIdx proof batchState beta gamma false

/-- Verify a full `BatchProof` against `sys`, returning the concatenated public claims
on acceptance. When `allowBelowFloor = false` and `allowInactivePrep = false`
(production defaults), enforces both the full Aiur 128-bit security floor and
active-preprocessed-circuit parity; the waivers are strictly for test-harness fixtures. -/
def verifyBatchWithFloor (sys : StarkSystem) (batch : BatchProof)
    (maxLogDeg : Nat := sys.unpinnedMaxLogDegree)
    (allowBelowFloor : Bool := false)
    (allowInactivePrep : Bool := false) : Option (Array (Array F)) := do
  if !validatePreambleWithFloor sys batch maxLogDeg allowBelowFloor allowInactivePrep then none
  let (batchState, beta, gamma) ← batchChallenger sys batch.preamble
  let mut total ← messagesAccumulator? beta gamma batch.preamble.messages
  let mut allClaims : Array (Array F) := #[]
  for s in [0:batch.preamble.headers.size] do
    let some h := batch.preamble.headers[s]? | none
    let some p := batch.proofs[s]? | none
    let residual ← verifyShardWithOpts sys h s p batchState beta gamma allowInactivePrep
    total := total.add residual
    allClaims := allClaims ++ h.claims
  if total != GoldilocksExt3.zero then none
  pure allClaims

/-- Verify a full `BatchProof` against `sys` under production security-floor and
active-preprocessed enforcement, returning the concatenated public claims on acceptance. -/
def verifyBatch (sys : StarkSystem) (batch : BatchProof)
    (maxLogDeg : Nat := sys.unpinnedMaxLogDegree) : Option (Array (Array F)) :=
  verifyBatchWithFloor sys batch maxLogDeg false false

/-- The parameters reach `128` provable unique-decoding query bits
(`stark_key::security`, `Aiur.provableUdMillibits ≥ 128000`). -/
def udBits128Ok (p : StarkParams) : Bool :=
  match Aiur.provableUdMillibits ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ with
  | some mb => decide (Aiur.minProvableSecurityBits128 * 1000 ≤ mb)
  | none => false

/-- The lookups of all circuits of the key (`StarkVerifier::lookups_total`). -/
def lookupsTotal (sys : StarkSystem) : Nat :=
  sys.circuits.foldl (fun acc c => acc + c.lookups.size) 0

/-- The longest lookup message of the key, at least `3` (`StarkVerifier::message_len_max`,
`stark_key::admission`'s `max(3, longest lookup message)`). -/
def messageLenMax (sys : StarkSystem) : Nat :=
  sys.circuits.foldl (fun acc c => c.lookups.foldl (fun a l => max a l.args.size) acc) 3

/-- The lookup messages of a batch of `MAX_BATCH_SHARDS` shards at the largest trace height
`2^(31 - logBlowup)` (`StarkSystem.unpinnedMaxLogDegree`) with every circuit active, one claim per
shard, and the `2 · MAX_CLOSURE_PAIRS` closure messages: `2^16 · (1 + 2^maxLogDegree · lookups) + 2^17`. -/
def unpinnedItems (sys : StarkSystem) : Nat :=
  MAX_BATCH_SHARDS * (1 + 2 ^ sys.unpinnedMaxLogDegree * lookupsTotal sys) +
    2 * MAX_CLOSURE_PAIRS

/-- `Admissible.zetaDegree` capped at `Pinned.roundBudget + 1` (preserving exactness of
`5 * unpinnedZetaBound + cosetBound ≤ Pinned.roundBudget` while staying `O(|nodes|)`). -/
def unpinnedZetaDegree (c : SysCircuit) (n dcol : Nat) : Nat :=
  let factors := max c.lookupGroupSize 1 + 1
  let maxNode := (wireSweepDegCapped (Pinned.roundBudget + 1) dcol (n - 1) c.nodes).foldl max 0
  max (factors * max maxNode (max dcol (n - 1))) (n * c.quotientDegree + dcol)

/-- Maximum `zetaDegree` over `sys.circuits` at `n = 2 ^ sys.unpinnedMaxLogDegree`. -/
def unpinnedZetaBound (sys : StarkSystem) : Nat := Id.run do
  let n := 2 ^ sys.unpinnedMaxLogDegree
  let mut best := 0
  for c in sys.circuits do
    best := max best (unpinnedZetaDegree c n n)
  return best

/-- Constraint-folding and OOD `ζ`-round budget check (`L = 5` Johnson list size covers both
1-shard Johnson and multi-shard UD `L = 1`) at `Pinned.roundBudget`. -/
def unpinnedZetaAndConstraintsOk (sys : StarkSystem) : Bool :=
  let constraintBound := sys.circuits.foldl (fun acc c =>
    max acc (c.zeros.size + max c.logupGroupCount 1 * 3)) 0
  let zb := unpinnedZetaBound sys
  let cosetBound := 8 * sys.circuits.size * 2 ^ (sys.unpinnedMaxLogDegree + sys.params.logBlowup)
  decide (5 * (constraintBound - 1) ≤ Pinned.roundBudget) &&
    decide (5 * zb + cosetBound ≤ Pinned.roundBudget)

/-- The lookup messages of a 1-shard unpinned batch at the largest trace height
`2^(31 - logBlowup)` (`StarkSystem.unpinnedMaxLogDegree`), one claim, and the
`2 · MAX_CLOSURE_PAIRS` closure messages: `1 + 2^maxLogDegree · lookups + 2^17`. -/
def unpinnedSingleShardItems (sys : StarkSystem) : Nat :=
  1 + 2 ^ sys.unpinnedMaxLogDegree * lookupsTotal sys + 2 * MAX_CLOSURE_PAIRS

/-- The `β`, `γ` lookup rounds, constraint-folding round, and OOD `ζ` round for a 1-shard
unpinned batch at Johnson list size `L = 5` and `Pinned.roundBudget`
(matching `Cryptix.CertiFRI.Stark.Admissible.numericOk p 3 5 B sys`,
`VerifyBytesUnpinnedNoFixed.lean:43-44, 114-115`, and Rust
`stark_key::admission::numeric_ok`). -/
def unpinnedSingleShardRoundsOk (sys : StarkSystem) : Bool :=
  decide (sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31) &&
    decide (5 * (2 * unpinnedSingleShardItems sys) ≤ Pinned.roundBudget) &&
    decide (5 * (2 * unpinnedSingleShardItems sys * messageLenMax sys) ≤ Pinned.roundBudget) &&
    unpinnedZetaAndConstraintsOk sys

/-- The `β`, `γ` lookup rounds, constraint-folding round, and OOD `ζ` round of CertiFRI's
`Admissible.numericOk` at the multi-shard Aiur bounds (`2^16` shards, one claim each, `2^17`
messages, `messageLenMax`, unique-decoding list size `L = 1`): `2 · items`, `2 · items · len`,
`5 · (constraintBound - 1)`, and `5 · zetaBound + cosetBound`, each at most `Pinned.roundBudget`,
with `unpinnedMaxLogDegree + logBlowup ≤ 31`
(`StarkVerifier::assert_unpinned_shards`, `stark_key::admission::unpinned_lookup_rounds_ok`). -/
def unpinnedRoundsOk (sys : StarkSystem) : Bool :=
  decide (sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31) &&
    decide (2 * unpinnedItems sys ≤ Pinned.roundBudget) &&
    decide (2 * unpinnedItems sys * messageLenMax sys ≤ Pinned.roundBudget) &&
    unpinnedZetaAndConstraintsOk sys

/-- **The rule for batches without stage-1 pinning**: either one shard whose 1-shard round
budgets hold (`unpinnedSingleShardRoundsOk`: `ROUND_BUDGET` at Johnson list size `L = 5`,
`zetaBound`, constraint/lookup bounds), or several shards when the parameters reach `128`
unique-decoding query bits and the key's `2^16`-shard round budgets hold (`unpinnedRoundsOk`).
Beyond the unique-decoding radius a stage-1 matrix may be close to several codewords; without
pinning a prover chooses, per shard and after the lookup challenges, which codeword each shard
follows, so cross-shard lookup balance needs either one shard or the unique-decoding regime,
where the list size is `1`. -/
def unpinnedShardsOk (sys : StarkSystem) (shards : Nat) : Bool :=
  (shards == 1 && unpinnedSingleShardRoundsOk sys) ||
    (udBits128Ok sys.params && unpinnedRoundsOk sys)

/-- Check that an optional caller-supplied `maxLogDeg?` does not exceed `sys.unpinnedMaxLogDegree`
and satisfies `maxLog + sys.params.logBlowup ≤ 31` (`VerifyBytesUnpinnedNoFixed.lean:44`). -/
def unpinnedMaxLogDegOk (sys : StarkSystem) (maxLogDeg? : Option Nat) : Bool :=
  match maxLogDeg? with
  | none => decide (sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31)
  | some m => decide (m ≤ sys.unpinnedMaxLogDegree && m + sys.params.logBlowup ≤ 31)

/-- Byte-level Multi-STARK batch verifier for keys without stage-1 pinning, with explicit
test-harness waivers. A batch is accepted only under `unpinnedShardsOk`, and any caller-supplied
`maxLogDeg? = some m` exceeding `sys.unpinnedMaxLogDegree` or `m + logBlowup > 31` is rejected. -/
def verifyBatchBytesWithFloor (vkBytes claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat := none)
    (allowBelowFloor : Bool := false)
    (allowInactivePrep : Bool := false) : Bool :=
  match StarkSystem.fromBytes vkBytes, decodeClaims claimsBytes, BatchProof.fromBytes proofBytes with
  | .ok sys, .ok expectedClaims, .ok batch =>
    let maxLog := maxLogDeg?.getD sys.unpinnedMaxLogDegree
    match (match maxLogDeg? with
      | none => some ()
      | some m =>
        if m ≤ sys.unpinnedMaxLogDegree && m + sys.params.logBlowup ≤ 31 then some ()
        else none) with
    | none => false
    | some () =>
      match verifyBatchWithFloor sys batch maxLog allowBelowFloor allowInactivePrep with
      | some foundClaims =>
        foundClaims == expectedClaims && unpinnedShardsOk sys batch.preamble.headers.size
      | none => false
  | _, _, _ => false

/-- Production byte-level Multi-STARK batch verifier for keys without stage-1 pinning, strictly
enforcing the Aiur 128-bit security floor, rejecting inactive preprocessed circuits, and
accepting several shards only under `unpinnedShardsOk`. -/
def verifyBatchBytesUnpinned (vkBytes claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat := none) : Bool :=
  verifyBatchBytesWithFloor vkBytes claimsBytes proofBytes maxLogDeg? false false

/-- **End-to-end production byte-level Multi-STARK batch verifier** (`vkBytes`, `claimsBytes`,
`proofBytes`). A key that `StarkSystem.fromBytes` accepts has the stage-1 pinning flag `0` and is
verified by `verifyBatchBytesUnpinned`; every other key by the pinned verifier
`Pinned.verifyBatchBytesPinned` (CertiFRI's `Profile.verifyBytesPinned` under the key's Aiur
profile), which rejects every key without the flag. `maxLogDeg?` applies to the unpinned
verifier only; the pinned one bounds trace heights by the key's system and row budgets. -/
def verifyBatchBytes (vkBytes claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat := none) : Bool :=
  match StarkSystem.fromBytes vkBytes with
  | .ok _ => verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg?
  | .error _ => Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes

/-- Compute the PCS `ClaimShape` of shard `p` under `sys` (independent of the OOD point `ζ`). -/
def shardPcsShape (sys : StarkSystem) (p : ShardProof) : Fri.ClaimShape :=
  let activeIndices := activeCircuitIndices p.active
  let s1 := (activeIndices.toList.zipIdx).map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := c.mainWidth, numPoints := 2 }
  let s2 := (activeIndices.toList.zipIdx).map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := c.stage2Width, numPoints := 2 }
  let q := (activeIndices.toList.zipIdx).map fun (ci, pos) =>
    let c := sys.circuits.getD ci default
    { logDegree := p.logDegrees.getD pos 0, width := 3 * c.quotientDegree, numPoints := 1 }
  let base : Fri.ClaimShape := [s1, s2, q]
  match sys.preprocessedCommit.bind fun cap => cap[0]? with
  | none => base
  | some _ =>
    let prep := (List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let c := sys.circuits.getD ci default
        match activeIndices.toList.idxOf? ci with
        | some pos =>
          some { logDegree := p.logDegrees.getD pos 0, width := c.preprocessedWidth, numPoints := 2 }
        | none =>
          some { logDegree := Nat.log2 c.preprocessedHeight, width := c.preprocessedWidth, numPoints := 1 }
    base ++ [prep]

/-- Tier-2 tensor challenge cap check (`kCol + kOpen ≤ 32`, matching
`Cryptix.CertiFRI.Stark.defaultTensorChallengeCap`) for one shard proof. -/
def shardTensorChallengeCapOk (sys : StarkSystem) (p : ShardProof) : Bool :=
  let shape := shardPcsShape sys p
  let kCol := Fri.tensorNumChallenges (Fri.maxWidth shape)
  let kOpen := Fri.tensorNumChallenges (Fri.maxOpeningsPerHeight sys.params.logBlowup shape)
  decide (kCol + kOpen ≤ 32)

/-- Production batch verifier with explicit Tier-2 tensor challenge cap enforcement
(`kCol + kOpen ≤ 32` for every shard, matching `Cryptix.CertiFRI.Stark.tensorCapOk`). -/
def verifyBatchTensorCapped (sys : StarkSystem) (batch : BatchProof)
    (maxLogDeg : Nat := sys.unpinnedMaxLogDegree) : Option (Array (Array F)) :=
  if batch.proofs.all (shardTensorChallengeCapOk sys) then
    verifyBatch sys batch maxLogDeg
  else
    none

/-- Byte-level batch verifier for keys without stage-1 pinning with explicit Tier-2 tensor
challenge cap enforcement (`kCol + kOpen ≤ 32` for every shard), the unpinned shard rule
(`unpinnedShardsOk`), and strict rejection of any caller-supplied `maxLogDeg? = some m`
exceeding `sys.unpinnedMaxLogDegree` or `m + logBlowup > 31`. -/
def verifyBatchBytesTensorCappedUnpinned (vkBytes claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat := none) : Bool :=
  match StarkSystem.fromBytes vkBytes, decodeClaims claimsBytes, BatchProof.fromBytes proofBytes with
  | .ok sys, .ok expectedClaims, .ok batch =>
    let maxLog := maxLogDeg?.getD sys.unpinnedMaxLogDegree
    match (match maxLogDeg? with
      | none => some ()
      | some m =>
        if m ≤ sys.unpinnedMaxLogDegree && m + sys.params.logBlowup ≤ 31 then some ()
        else none) with
    | none => false
    | some () =>
      match verifyBatchTensorCapped sys batch maxLog with
      | some foundClaims =>
        foundClaims == expectedClaims && unpinnedShardsOk sys batch.preamble.headers.size
      | none => false
  | _, _, _ => false

/-- End-to-end production byte-level batch verifier with explicit Tier-2 tensor challenge cap
enforcement on keys without stage-1 pinning (`verifyBatchBytesTensorCappedUnpinned`), and the
pinned verifier `Pinned.verifyBatchBytesPinned` on every other key, as in `verifyBatchBytes`. -/
def verifyBatchBytesTensorCapped (vkBytes claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat := none) : Bool :=
  match StarkSystem.fromBytes vkBytes with
  | .ok _ => verifyBatchBytesTensorCappedUnpinned vkBytes claimsBytes proofBytes maxLogDeg?
  | .error _ => Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes

private theorem option_bind_eq_some_v {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem ite_none_bind_eq_some_v {c : Prop} [Decidable c] {α β : Type} {f : α → Option β}
    {rest : Option β} {r : β} (h : (if c then (none : Option α) >>= f else rest) = some r) :
    ¬ c ∧ rest = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem pushOpenedRound_toList (vals : Array EF) (round : OpenedRound) :
    (pushOpenedRound vals round).toList =
      vals.toList ++ round.toList.flatMap fun mat => mat.toList.flatMap Array.toList := by
  unfold pushOpenedRound
  rw [← Array.foldl_toList]
  have hpt : ∀ (l : List EF) (acc : Array EF),
      (l.foldl (fun a v => a.push v) acc).toList = acc.toList ++ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih, Array.toList_push, List.append_assoc]
      rfl
  have hmat : ∀ (l : List (Array EF)) (acc : Array EF),
      (l.foldl (fun a pt => pt.foldl (fun a' v => a'.push v) a) acc).toList =
        acc.toList ++ l.flatMap Array.toList := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons pt pts ih =>
      intro acc
      rw [List.foldl_cons, ih, ← Array.foldl_toList, hpt, List.flatMap_cons, List.append_assoc]
  have hrnd : ∀ (l : List (Array (Array EF))) (acc : Array EF),
      (l.foldl (fun a mat => mat.foldl (fun a' pt => pt.foldl (fun a'' v => a''.push v) a') a) acc).toList =
        acc.toList ++ l.flatMap fun mat => mat.toList.flatMap Array.toList := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons mat mats ih =>
      intro acc
      rw [List.foldl_cons, ih, ← Array.foldl_toList, hmat, List.flatMap_cons, List.append_assoc]
  exact hrnd round.toList vals

/-- Exact flattened evaluation list produced by `buildPcsInputsWithOpts?`. -/
theorem buildPcsInputsWithOpts?_values_toList {sys : StarkSystem} {activeIndices : Array Nat}
    {proof : ShardProof} {zeta : EF} {allowInactivePrep : Bool}
    {shape : Fri.ClaimShape} {commits : Array D} {points values : Array EF}
    (h : buildPcsInputsWithOpts? sys activeIndices proof zeta allowInactivePrep =
      some (shape, commits, points, values)) :
    values.toList =
      (proof.stage1OpenedValues.toList.flatMap fun mat => mat.toList.flatMap Array.toList) ++
      (proof.stage2OpenedValues.toList.flatMap fun mat => mat.toList.flatMap Array.toList) ++
      (proof.quotientOpenedValues.toList.flatMap fun mat => mat.toList.flatMap Array.toList) ++
      match proof.preprocessedOpenedValues with
      | some prep => prep.toList.flatMap fun mat => mat.toList.flatMap Array.toList
      | none => [] := by
  unfold buildPcsInputsWithOpts? at h
  dsimp only at h
  obtain ⟨_, h⟩ := ite_none_bind_eq_some_v h
  obtain ⟨_, h⟩ := ite_none_bind_eq_some_v h
  obtain ⟨_, h⟩ := ite_none_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
  cases hpc : sys.preprocessedCommit <;> cases hpo : proof.preprocessedOpenedValues <;>
    simp only [hpc, hpo] at h
  · have h' := Option.some.inj h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨_, _, _, rfl⟩ := h'
    simp [pushOpenedRound_toList, List.append_assoc]
  · cases h
  · cases h
  · obtain ⟨_, h⟩ := ite_none_bind_eq_some_v h
    obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
    obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
    obtain ⟨_, _, h⟩ := option_bind_eq_some_v h
    obtain ⟨_, h⟩ := ite_none_bind_eq_some_v h
    have h' := Option.some.inj h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨_, _, _, rfl⟩ := h'
    simp [pushOpenedRound_toList, List.append_assoc]

private theorem claimRefs_length_v (logBlowup : Nat) (shape : Fri.ClaimShape) :
    (Fri.claimRefs logBlowup shape).length =
      ((Fri.pointRefs logBlowup shape).map (·.width)).sum := by
  unfold Fri.claimRefs
  rw [List.length_map, List.length_zipIdx, List.length_flatMap]
  have h : ∀ (l : List Fri.PointRef) (k : Nat),
      ((l.zipIdx k).map (fun x => x.1.width)).sum = (l.map (·.width)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p ps ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      rw [ih (k + 1)]
  simpa [List.length_map, List.length_range] using h (Fri.pointRefs logBlowup shape) 0

private theorem openingRefs_go_valueEnd_le :
    ∀ (ps : List Fri.PointRef) (ptIdx valStart : Nat) (o : Fri.OpeningRef),
      o ∈ Fri.openingRefs.go ps ptIdx valStart →
      o.valueStart + o.width ≤ valStart + (ps.map (·.width)).sum
  | [], _, _, _, h => nomatch h
  | p :: ps, ptIdx, valStart, o, h => by
    simp only [Fri.openingRefs.go, List.mem_cons] at h
    rcases h with rfl | hmem
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have ih := openingRefs_go_valueEnd_le ps (ptIdx + 1) (valStart + p.width) o hmem
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem openingRefs_valueEnd_le (logBlowup : Nat) (shape : Fri.ClaimShape)
    {o : Fri.OpeningRef} (ho : o ∈ Fri.openingRefs logBlowup shape) :
    o.valueStart + o.width ≤ (Fri.claimRefs logBlowup shape).length := by
  rw [claimRefs_length_v]
  simpa using openingRefs_go_valueEnd_le (Fri.pointRefs logBlowup shape) 0 0 o ho

private theorem pointRefEntries_eq_openingRefs (logBlowup : Nat) (shape : Fri.ClaimShape) :
    pointRefEntries logBlowup shape =
      (Fri.openingRefs logBlowup shape).map fun o =>
        (⟨o.batch, o.matrix, o.logHeight, o.width⟩, o.pointIdx, o.valueStart) := by
  unfold pointRefEntries Fri.openingRefs
  have hgo : ∀ (ps : List Fri.PointRef) (out : List (Fri.PointRef × Nat × Nat)) (ptIdx valOff : Nat),
      (Id.run (forIn ps (out, ptIdx, valOff) fun p s =>
        pure (.yield (s.1 ++ [(p, s.2.1, s.2.2)], s.2.1 + 1, s.2.2 + p.width)))).1 =
        out ++ (Fri.openingRefs.go ps ptIdx valOff).map fun o =>
          (⟨o.batch, o.matrix, o.logHeight, o.width⟩, o.pointIdx, o.valueStart) := by
    intro ps
    induction ps with
    | nil => intro out ptIdx valOff; simp [Fri.openingRefs.go]
    | cons p ps ih =>
      intro out ptIdx valOff
      rw [List.forIn_cons]
      change (Id.run (forIn ps (out ++ [(p, ptIdx, valOff)], ptIdx + 1, valOff + p.width) fun p s =>
        pure (.yield (s.1 ++ [(p, s.2.1, s.2.2)], s.2.1 + 1, s.2.2 + p.width)))).1 = _
      rw [ih, Fri.openingRefs.go, List.map_cons, List.append_assoc]
      rfl
  simpa using hgo (Fri.pointRefs logBlowup shape) [] 0 0

private theorem extract_eq_claimedRow (values : Array EF) (o : Fri.OpeningRef)
    (hle : o.valueStart + o.width ≤ values.size) :
    values.extract o.valueStart (o.valueStart + o.width) = Fri.claimedRow values o := by
  unfold Fri.claimedRow
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h1 h2
    have hi : i < o.width := by simpa using h2
    simp only [Array.getElem_extract, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega : o.valueStart + i < values.size), Option.getD_some]

private theorem zipIdx_map_eq {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), (l.map f).zipIdx k = (l.zipIdx k).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | _ :: xs, k => by simp [List.zipIdx_cons, zipIdx_map_eq f xs (k + 1)]

private theorem list_foldl_congr_mem {α β : Type} (l : List α) (init : β) (f g : β → α → β)
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.foldl_cons, h init a (List.mem_cons_self ..)]
    exact ih _ (fun acc x hx => h acc x (List.mem_cons_of_mem _ hx))

private theorem reducedOpeningTensorLevel_eq (sched : Fri.TensorSchedule EF) (x : EF)
    (points values : Array EF) (rows : Array (Array (Array F)))
    (l : List Fri.OpeningRef)
    (hbound : ∀ o ∈ l, o.valueStart + o.width ≤ values.size) :
    reducedOpeningTensorLevel sched x points values rows
        (l.map fun o => (⟨o.batch, o.matrix, o.logHeight, o.width⟩, o.pointIdx, o.valueStart)) =
      Fri.reducedOpeningTensor sched x
        (l.zipIdx.map fun (o, oIdx) =>
          (oIdx, points.getD o.pointIdx 0, Fri.claimedRow values o,
            Fri.openedRow rows o.batch o.matrix)) := by
  unfold reducedOpeningTensorLevel Fri.reducedOpeningTensor
  rw [zipIdx_map_eq, List.foldl_map, List.foldl_map]
  apply list_foldl_congr_mem
  intro acc ⟨o, oIdx⟩ hmem
  have ho : o ∈ l := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hmem)
  dsimp only
  rw [extract_eq_claimedRow values o (hbound o ho)]
  rfl

/-- Express `verifyFriTensorWith` purely in terms of CertiFRI's public `Fri.levelOpenings`
and `Fri.reducedOpeningsTensor` (eliminating private helpers), leaving only `widthsOk` as
the difference from `Fri.verifyWithTensor`. -/
theorem verifyFriTensorWith_eq_certifri_parts
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {params : FriParams} {shape : Fri.ClaimShape}
    {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    {ch : TensorFriChallenges EF}
    (hvals : values.size = (Fri.claimRefs params.logBlowup shape).length) :
    verifyFriTensorWith inputMmcs friMmcs params shape commitments points values proof ch =
      let n := Fri.logMaxHeight params.logBlowup shape
      let rounds := Fri.numRounds params shape
      let levelArr := Array.ofFn (n := rounds + 1) fun j =>
        Fri.levelOpenings params.logBlowup shape n j.val
      let results := Array.ofFn (n := params.numQueries) fun t =>
        let idx := ch.indices.getD t.val 0
        let rows := Fri.queryRows proof t.val
        let ros := Fri.reducedOpeningsTensor (F := F) n rounds (fun j => levelArr.getD j [])
          ch.schedule points values rows idx
        let chain := Fri.foldChain (F := F) n ros (fun i => Fri.sibling proof i t.val)
          ch.betas idx rounds
        let distinct := (Fri.pointRefs params.logBlowup shape).zipIdx.all fun (p, pointIdx) =>
          !(points.getD pointIdx 0 -
            Fri.cosetPoint (F := F) n (n - p.logHeight) (idx >>> (n - p.logHeight)) == 0)
        let constOk := params.logFinalPolyLen != 0 || ros.getD rounds 0 == 0
        let finalOk := chain.1 ==
          Cryptix.CertiFRI.horner proof.finalPoly
            (ExtensionOps.embed (Fri.domainPoint (F := F) n rounds (idx >>> rounds)))
        ({ ok := distinct && constOk && finalOk, rows := chain.2 } : Fri.QueryResult EF)
      ch.powOk && ch.indices.size == params.numQueries
        && (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ n))
        && Fri.inputChecks inputMmcs params shape commitments proof.inputOpenings ch.indices
        && results.all (·.ok)
        && Fri.commitChecks friMmcs params.numQueries n rounds proof.commitPhaseCommits
            proof.commitPhaseOpenings ch.indices (results.map (·.rows)) := by
  unfold verifyFriTensorWith
  dsimp only
  let n := Fri.logMaxHeight params.logBlowup shape
  let rounds := Fri.numRounds params shape
  let toEntry : Fri.OpeningRef → Fri.PointRef × Nat × Nat := fun o =>
    (⟨o.batch, o.matrix, o.logHeight, o.width⟩, o.pointIdx, o.valueStart)
  have hgetD_ofFn : ∀ {α : Type} {m : Nat} (f : Fin m → α) (j : Nat) (d : α),
      (Array.ofFn f).getD j d = if h : j < m then f ⟨j, h⟩ else d := by
    intro α m f j d
    rw [Array.getD_eq_getD_getElem?]
    by_cases hj : j < m
    · have hsz : j < (Array.ofFn f).size := by simpa using hj
      rw [Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn]
      simp [hj]
    · have hsz : (Array.ofFn f).size ≤ j := by simp; omega
      rw [Array.getElem?_eq_none hsz, Option.getD_none]
      simp [hj]
  have hlevel : ∀ j : Nat,
      (Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
        (pointRefEntries params.logBlowup shape).filter fun (p, _, _) => p.logHeight + k.val == n).getD j [] =
      ((Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
        Fri.levelOpenings params.logBlowup shape n k.val).getD j []).map toEntry := by
    intro j
    rw [hgetD_ofFn, hgetD_ofFn]
    by_cases hj : j < rounds + 1
    · simp only [hj, ↓reduceDIte, pointRefEntries_eq_openingRefs, Fri.levelOpenings]
      rw [List.filter_map]
      rfl
    · simp only [hj, ↓reduceDIte, List.map_nil]
  have hros : ∀ (t : Fin params.numQueries),
      (Array.ofFn (n := rounds + 1) fun j =>
        reducedOpeningTensorLevel ch.schedule
          (Fri.cosetPoint (F := F) n j.val (ch.indices.getD t.val 0 >>> j.val))
          points values (Fri.queryRows proof t.val)
          ((Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
            (pointRefEntries params.logBlowup shape).filter fun (p, _, _) =>
              p.logHeight + k.val == n).getD j.val [])) =
      Fri.reducedOpeningsTensor (F := F) n rounds
        (fun j => (Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
          Fri.levelOpenings params.logBlowup shape n k.val).getD j [])
        ch.schedule points values (Fri.queryRows proof t.val) (ch.indices.getD t.val 0) := by
    intro t
    unfold Fri.reducedOpeningsTensor
    congr 1
    funext j
    rw [hlevel j.val]
    apply reducedOpeningTensorLevel_eq
    intro o ho
    rw [hgetD_ofFn] at ho
    simp only [j.isLt, ↓reduceDIte] at ho
    have hmem : o ∈ Fri.openingRefs params.logBlowup shape :=
      (List.mem_filter.mp ho).1
    rw [hvals]
    exact openingRefs_valueEnd_le params.logBlowup shape hmem
  have hres :
      (Array.ofFn (n := params.numQueries) fun t =>
        let idx := ch.indices.getD t.val 0
        let rows := Fri.queryRows proof t.val
        let ros := Array.ofFn (n := rounds + 1) fun j =>
          reducedOpeningTensorLevel ch.schedule
            (Fri.cosetPoint (F := F) n j.val (idx >>> j.val))
            points values rows
            ((Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
              (pointRefEntries params.logBlowup shape).filter fun (p, _, _) =>
                p.logHeight + k.val == n).getD j.val [])
        let chain := Fri.foldChain (F := F) n ros (fun i => Fri.sibling proof i t.val)
          ch.betas idx rounds
        let distinct := (Fri.pointRefs params.logBlowup shape).zipIdx.all fun (p, pointIdx) =>
          !(points.getD pointIdx 0 -
            Fri.cosetPoint (F := F) n (n - p.logHeight) (idx >>> (n - p.logHeight)) == 0)
        let constOk := params.logFinalPolyLen != 0 || ros.getD rounds 0 == 0
        let finalOk := chain.1 ==
          Cryptix.CertiFRI.horner proof.finalPoly
            (ExtensionOps.embed (Fri.domainPoint (F := F) n rounds (idx >>> rounds)))
        ({ ok := distinct && constOk && finalOk, rows := chain.2 } : Fri.QueryResult EF)) =
      (Array.ofFn (n := params.numQueries) fun t =>
        let idx := ch.indices.getD t.val 0
        let rows := Fri.queryRows proof t.val
        let ros := Fri.reducedOpeningsTensor (F := F) n rounds
          (fun j => (Array.ofFn (n := rounds + 1) fun (k : Fin (rounds + 1)) =>
            Fri.levelOpenings params.logBlowup shape n k.val).getD j [])
          ch.schedule points values rows idx
        let chain := Fri.foldChain (F := F) n ros (fun i => Fri.sibling proof i t.val)
          ch.betas idx rounds
        let distinct := (Fri.pointRefs params.logBlowup shape).zipIdx.all fun (p, pointIdx) =>
          !(points.getD pointIdx 0 -
            Fri.cosetPoint (F := F) n (n - p.logHeight) (idx >>> (n - p.logHeight)) == 0)
        let constOk := params.logFinalPolyLen != 0 || ros.getD rounds 0 == 0
        let finalOk := chain.1 ==
          Cryptix.CertiFRI.horner proof.finalPoly
            (ExtensionOps.embed (Fri.domainPoint (F := F) n rounds (idx >>> rounds)))
        ({ ok := distinct && constOk && finalOk, rows := chain.2 } : Fri.QueryResult EF)) := by
    congr 1
    funext t
    dsimp only
    rw [hros t]
  rw [hres]

/-! ## Which verifier runs -/

/-- On a key that `StarkSystem.fromBytes` accepts, `verifyBatchBytes` is the unpinned verifier. -/
theorem verifyBatchBytes_of_fromBytes_ok {vkBytes : ByteArray} {sys : StarkSystem}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys) (claimsBytes proofBytes : ByteArray)
    (maxLogDeg? : Option Nat) :
    verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? =
      verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? := by
  simp only [verifyBatchBytes, hsys]

/-- **On a key with stage-1 pinning, `verifyBatchBytes` is the pinned verifier**: CertiFRI's key
decoder and Ix's read the pinning flag at the same place (`Pinned.decodeKey_rawKeyFlagWord`), so
`StarkSystem.fromBytes` rejects the key. -/
theorem verifyBatchBytes_of_pinned {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat) :
    verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? =
      Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes := by
  unfold verifyBatchBytes
  split
  · rename_i sys hsys
    exact absurd hsys (Pinned.fromBytes_error_of_pinned hk hpin sys)
  · rfl

/-- `verifyBatchBytesTensorCapped` is the pinned verifier on a key with stage-1 pinning. -/
theorem verifyBatchBytesTensorCapped_of_pinned {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat) :
    verifyBatchBytesTensorCapped vkBytes claimsBytes proofBytes maxLogDeg? =
      Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes := by
  unfold verifyBatchBytesTensorCapped
  split
  · rename_i sys hsys
    exact absurd hsys (Pinned.fromBytes_error_of_pinned hk hpin sys)
  · rfl

/-- **What acceptance means**: either the key decodes under `StarkSystem.fromBytes` (so its
pinning flag is `0`) and the unpinned verifier accepts, or it does not and the pinned verifier
accepts (so CertiFRI's decoder accepts the key with the pinning flag set). -/
theorem verifyBatchBytes_eq_true {vkBytes claimsBytes proofBytes : ByteArray}
    {maxLogDeg? : Option Nat}
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    (∃ sys, StarkSystem.fromBytes vkBytes = .ok sys ∧
        verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) ∨
      ((∀ sys, StarkSystem.fromBytes vkBytes ≠ .ok sys) ∧
        Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) := by
  unfold verifyBatchBytes at h
  split at h
  · rename_i sys hsys
    exact Or.inl ⟨sys, hsys, h⟩
  · rename_i e hsys
    exact Or.inr ⟨fun sys hs => (by rw [hsys] at hs; cases hs), h⟩

/-- **Acceptance without pinning**: the key, the claims and the batch decode, `verifyBatch`
returns the expected claims, and either the batch has one shard within `unpinnedSingleShardRoundsOk`
or the parameters reach `128` unique-decoding bits and `unpinnedRoundsOk` holds. -/
theorem verifyBatchBytesUnpinned_eq_true {vkBytes claimsBytes proofBytes : ByteArray}
    {maxLogDeg? : Option Nat}
    (h : verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    ∃ sys batch expected found, StarkSystem.fromBytes vkBytes = .ok sys ∧
      decodeClaims claimsBytes = .ok expected ∧ BatchProof.fromBytes proofBytes = .ok batch ∧
      verifyBatch sys batch (maxLogDeg?.getD sys.unpinnedMaxLogDegree) = some found ∧
      (found == expected) = true ∧
      ((batch.preamble.headers.size = 1 ∧ unpinnedSingleShardRoundsOk sys = true) ∨
        (udBits128Ok sys.params = true ∧ unpinnedRoundsOk sys = true)) := by
  unfold verifyBatchBytesUnpinned verifyBatchBytesWithFloor at h
  split at h
  · rename_i sys expected batch hsys hcl hb
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i found hfound
        simp only [Bool.and_eq_true, unpinnedShardsOk, Bool.or_eq_true] at h
        exact ⟨sys, batch, expected, found, hsys, hcl, hb, hfound, h.1,
          h.2.imp (fun h1 => ⟨beq_iff_eq.mp h1.1, h1.2⟩) id⟩
      · cases h
  · cases h

private theorem unpinnedShardsOk_maxLog_add_le {sys : StarkSystem} {shards : Nat}
    (h : unpinnedShardsOk sys shards = true) :
    sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31 := by
  simp only [unpinnedShardsOk, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
  · simp only [unpinnedSingleShardRoundsOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1
  · simp only [unpinnedRoundsOk, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1.1.1

/-- **Finding 32 `maxLogDeg?` cap soundness (`verifyBatchBytesWithFloor`):**
whenever `verifyBatchBytesWithFloor` accepts for a key decoding to `sys`, the effective
`maxLogDeg` never exceeds `sys.unpinnedMaxLogDegree` and satisfies
`maxLog + sys.params.logBlowup ≤ 31`. -/
theorem verifyBatchBytesWithFloor_maxLogDeg_le
    {vkBytes claimsBytes proofBytes : ByteArray} {sys : StarkSystem}
    {maxLogDeg? : Option Nat} {allowBelowFloor allowInactivePrep : Bool}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys)
    (h : verifyBatchBytesWithFloor vkBytes claimsBytes proofBytes maxLogDeg?
      allowBelowFloor allowInactivePrep = true) :
    maxLogDeg?.getD sys.unpinnedMaxLogDegree ≤ sys.unpinnedMaxLogDegree ∧
      maxLogDeg?.getD sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31 := by
  unfold verifyBatchBytesWithFloor at h
  rw [hsys] at h
  cases hcl : decodeClaims claimsBytes with
  | error _ => simp [hcl] at h
  | ok expected =>
    cases hb : BatchProof.fromBytes proofBytes with
    | error _ => simp [hcl, hb] at h
    | ok batch =>
      simp only [hcl, hb] at h
      cases maxLogDeg? with
      | none =>
        simp only [Option.getD_none] at h ⊢
        cases hvb : verifyBatchWithFloor sys batch sys.unpinnedMaxLogDegree
            allowBelowFloor allowInactivePrep with
        | none => simp [hvb] at h
        | some found =>
          simp only [hvb, Bool.and_eq_true] at h
          exact ⟨Nat.le_refl _, unpinnedShardsOk_maxLog_add_le h.2⟩
      | some m =>
        simp only [Option.getD_some] at h ⊢
        by_cases hm : m ≤ sys.unpinnedMaxLogDegree ∧ m + sys.params.logBlowup ≤ 31
        · exact hm
        · have hbf : (decide (m ≤ sys.unpinnedMaxLogDegree) &&
              decide (m + sys.params.logBlowup ≤ 31)) = false := by
            cases h1 : decide (m ≤ sys.unpinnedMaxLogDegree) <;>
            cases h2 : decide (m + sys.params.logBlowup ≤ 31)
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hm
          simp [hbf] at h

/-- **Finding 32 `maxLogDeg?` cap soundness (`verifyBatchBytesUnpinned`):**
any accepted call enforces `maxLog ≤ sys.unpinnedMaxLogDegree` and `maxLog + logBlowup ≤ 31`. -/
theorem verifyBatchBytesUnpinned_maxLogDeg_le
    {vkBytes claimsBytes proofBytes : ByteArray} {sys : StarkSystem} {maxLogDeg? : Option Nat}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys)
    (h : verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    maxLogDeg?.getD sys.unpinnedMaxLogDegree ≤ sys.unpinnedMaxLogDegree ∧
      maxLogDeg?.getD sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31 :=
  verifyBatchBytesWithFloor_maxLogDeg_le hsys h

/-- **Finding 32 `maxLogDeg?` cap soundness (`verifyBatchBytesTensorCappedUnpinned`):**
any accepted call enforces `maxLog ≤ sys.unpinnedMaxLogDegree` and `maxLog + logBlowup ≤ 31`. -/
theorem verifyBatchBytesTensorCappedUnpinned_maxLogDeg_le
    {vkBytes claimsBytes proofBytes : ByteArray} {sys : StarkSystem} {maxLogDeg? : Option Nat}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys)
    (h : verifyBatchBytesTensorCappedUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    maxLogDeg?.getD sys.unpinnedMaxLogDegree ≤ sys.unpinnedMaxLogDegree ∧
      maxLogDeg?.getD sys.unpinnedMaxLogDegree + sys.params.logBlowup ≤ 31 := by
  unfold verifyBatchBytesTensorCappedUnpinned at h
  rw [hsys] at h
  cases hcl : decodeClaims claimsBytes with
  | error _ => simp [hcl] at h
  | ok expected =>
    cases hb : BatchProof.fromBytes proofBytes with
    | error _ => simp [hcl, hb] at h
    | ok batch =>
      simp only [hcl, hb] at h
      cases maxLogDeg? with
      | none =>
        simp only [Option.getD_none] at h ⊢
        cases hvb : verifyBatchTensorCapped sys batch sys.unpinnedMaxLogDegree with
        | none => simp [hvb] at h
        | some found =>
          simp only [hvb, Bool.and_eq_true] at h
          exact ⟨Nat.le_refl _, unpinnedShardsOk_maxLog_add_le h.2⟩
      | some m =>
        simp only [Option.getD_some] at h ⊢
        by_cases hm : m ≤ sys.unpinnedMaxLogDegree ∧ m + sys.params.logBlowup ≤ 31
        · exact hm
        · have hbf : (decide (m ≤ sys.unpinnedMaxLogDegree) &&
              decide (m + sys.params.logBlowup ≤ 31)) = false := by
            cases h1 : decide (m ≤ sys.unpinnedMaxLogDegree) <;>
            cases h2 : decide (m + sys.params.logBlowup ≤ 31)
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hm
          simp [hbf] at h

/-- **Finding 32 rejection theorem:** any caller-supplied `maxLogDeg? = some m` with
`m > sys.unpinnedMaxLogDegree` is unconditionally rejected by `verifyBatchBytesUnpinned`. -/
theorem verifyBatchBytesUnpinned_rejects_gt_maxLogDeg
    {vkBytes claimsBytes proofBytes : ByteArray} {sys : StarkSystem} {m : Nat}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys) (hgt : sys.unpinnedMaxLogDegree < m) :
    verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes (some m) = false := by
  cases h : verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes (some m) with
  | false => rfl
  | true =>
    have hle := (verifyBatchBytesUnpinned_maxLogDeg_le hsys h).1
    simp only [Option.getD_some] at hle
    omega

/-- **Finding 32 rejection theorem:** any caller-supplied `maxLogDeg? = some m` with
`m > sys.unpinnedMaxLogDegree` is unconditionally rejected by `verifyBatchBytesTensorCappedUnpinned`. -/
theorem verifyBatchBytesTensorCappedUnpinned_rejects_gt_maxLogDeg
    {vkBytes claimsBytes proofBytes : ByteArray} {sys : StarkSystem} {m : Nat}
    (hsys : StarkSystem.fromBytes vkBytes = .ok sys) (hgt : sys.unpinnedMaxLogDegree < m) :
    verifyBatchBytesTensorCappedUnpinned vkBytes claimsBytes proofBytes (some m) = false := by
  cases h : verifyBatchBytesTensorCappedUnpinned vkBytes claimsBytes proofBytes (some m) with
  | false => rfl
  | true =>
    have hle := (verifyBatchBytesTensorCappedUnpinned_maxLogDeg_le hsys h).1
    simp only [Option.getD_some] at hle
    omega

/-- **Acceptance with pinning**: on a key with the pinning flag set, `verifyBatchBytes` accepts
exactly when Ix's key checks hold, the messages the proof carries (`Pinned.proofMessagesBytes`)
and the batch pass Ix's batch checks, and CertiFRI's pinned byte verifier accepts the claims and
those messages under the key's Aiur profile. -/
theorem verifyBatchBytes_pinned_eq_true {vkBytes claimsBytes proofBytes : ByteArray}
    {maxLogDeg? : Option Nat} {key : Cryptix.CertiFRI.P3.Wire.Key}
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    Pinned.keyOk key = true ∧
      Pinned.batchPolicyOk key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      (Pinned.aiurProfile key).verifyBytesPinned vkBytes claimsBytes
        (Pinned.proofMessagesBytes proofBytes) proofBytes = true := by
  rw [verifyBatchBytes_of_pinned hk hpin] at h
  obtain ⟨key', hk', hkey, hpol, hv⟩ := Pinned.verifyBatchBytesPinned_eq_true h
  rw [hk] at hk'
  cases hk'
  exact ⟨hkey, hpol, hv⟩

/-! ## Regression Controls: Finding 16B (1-shard unpinned `ROUND_BUDGET` / `zetaBound`) -/

section Finding16UnpinnedControls

private def finding16ZetaOverflowSys : StarkSystem := Id.run do
  let mut nodes : Array GraphNode := #[.var .main .current 0]
  -- At `unpinnedMaxLogDegree = 29` (`n = 2^29`), 32 squarings yield degree `2^61`,
  -- so `5 * unpinnedZetaBound = 10 * 2^61 > ROUND_BUDGET`.
  for i in [0:32] do
    nodes := nodes.push (.mul i i)
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[], lookups := #[] }
  return {
    vkDigest := computeVkDigest #[c]
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none]
  }

private def finding16LookupRoundOverflowSys : StarkSystem :=
  -- At `unpinnedMaxLogDegree = 29`, 1 shard needs `lookupsTotal * messageLenMax ≤ ⌊ROUND_BUDGET / 2^30⌋ ≈ 1.288e10`.
  -- With `650_001` lookups (`100` circuits × `6500` + `1` wide lookup) and `messageLenMax = 20_000`:
  -- `2 * (2^29 * 650_001) * 20_000 ≈ 1.396e19 > 1.3835e19 = ROUND_BUDGET`.
  let cWide : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := #[{ multiplicity := 0, args := Array.replicate 20000 0 }] }
  let cMany : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := Array.replicate 6500 { multiplicity := 0, args := #[] } }
  let circuits := #[cWide] ++ Array.replicate 100 cMany
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits
    preprocessedCommit := none
    preprocessedIndices := Array.replicate circuits.size none }

-- Finding 16B: 1-shard unpinned batch must NOT skip `ROUND_BUDGET` or `zetaBound`
#guard unpinnedShardsOk finding16ZetaOverflowSys 1 == false
#guard unpinnedShardsOk finding16LookupRoundOverflowSys 1 == false

end Finding16UnpinnedControls

/-! ## Regression Controls: Wave 17 Finding 32 (Johnson `L = 5` Budget & `maxLogDeg?` Cap) -/

section Finding32UnpinnedControls

/-- Exact Finding 32 wire-valid 1-circuit counterexample: `logBlowup = 2`
(`unpinnedMaxLogDegree = 29`), `65_535` lookups (`≤ u16::MAX`), `messageLenMax = 50_000`
(`≤ u16::MAX`).
- `items = 1 + 2^29 * 65_535 + 2^17 = 35_183_835_348_993`.
- Without Johnson factor `L = 5`: `2 * items * 50_000 = 3_518_383_534_899_300_000 ≤ Pinned.roundBudget`.
- With Johnson factor `L = 5`: `5 * (2 * items * 50_000) = 17_591_917_674_496_500_000 > Pinned.roundBudget`. -/
private def finding32JohnsonCounterexampleSys : StarkSystem :=
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[],
      lookups := #[{ multiplicity := 0, args := Array.replicate 50000 0 }] ++
        Array.replicate 65534 { multiplicity := 0, args := #[] } }
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

private def finding32Lb2Sys : StarkSystem :=
  let c : SysCircuit :=
    { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
      nodes := #[.const Goldilocks.one], zeros := #[], lookups := #[] }
  { vkDigest := default
    params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 128, commitPowBits := 0, queryPowBits := 20 }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

-- Exact Finding 32 counterexample arithmetic & rejection:
-- `2 * items * len ≤ roundBudget` (would have passed without `L = 5`),
-- `5 * (2 * items * len) > roundBudget` (REJECTED with `L = 5`)!
#guard lookupsTotal finding32JohnsonCounterexampleSys == 65535
#guard messageLenMax finding32JohnsonCounterexampleSys == 50000
#guard unpinnedSingleShardItems finding32JohnsonCounterexampleSys == 35183835348993
#guard decide (2 * unpinnedSingleShardItems finding32JohnsonCounterexampleSys *
    messageLenMax finding32JohnsonCounterexampleSys ≤ Pinned.roundBudget) == true
#guard decide (5 * (2 * unpinnedSingleShardItems finding32JohnsonCounterexampleSys *
    messageLenMax finding32JohnsonCounterexampleSys) ≤ Pinned.roundBudget) == false
#guard unpinnedSingleShardRoundsOk finding32JohnsonCounterexampleSys == false
#guard unpinnedShardsOk finding32JohnsonCounterexampleSys 1 == false

-- Finding 32 `maxLogDeg? = some 30` at `lb = 2` (`unpinnedMaxLogDegree = 29`) must be REJECTED
-- while `none` and `some 29` are permitted.
#guard finding32Lb2Sys.unpinnedMaxLogDegree == 29
#guard unpinnedMaxLogDegOk finding32Lb2Sys none == true
#guard unpinnedMaxLogDegOk finding32Lb2Sys (some 29) == true
#guard unpinnedMaxLogDegOk finding32Lb2Sys (some 30) == false

end Finding32UnpinnedControls

end Ix.Cert.MultiStark

import IxCCArgument.AccFfi
import Cryptix.CertiFRI.Prover.Stark

/-!
# Live End-to-End `AccFfi` Test, Pure-`v7` / `v7-zk` STARK & Linked Static W^X ELF64 Execution Suite

Runs live on x86-64 Linux (Build Xeon `44.223.49.240`):
1. Canonical wire codec round-trip, injectivity, truncation/trailing-byte rejection, and
   `Ix.Claim.de` / `UnifiedBinaryCertV1` disjointness checks;
2. `checkCodeSafe` checks on all 4 real Stage-1 proved `IxMP` kernels (`ixmp_add_n`,
   `ixmp_sub_n`, `ixmp_addmul1_adx`, `ixmp_addmul2_adx`) plus negative ISA & stack controls;
3. **Real live 128-bit CDHZ25 Pure-`v7` (`F9 00`) AND `< 500 KiB` Pure-`v7-zk` (`F9 02`)
   STARK proving & fail-closed verification** (`ep1Lb4Params`: `lb=4, mla=3, lfp=8,
   numQueries=136, queryPowBits=28`, parallel 64-thread 8-way BLAKE2b-512 PoW grinder):
   - Transparent `F9 00` `.ixffi` for `ixmp_sub_n` (`logDegree = 8`), verified live;
   - Hiding `< 500 KiB` `F9 02` `.ixffi` for `ixmp_add_n` (`logDegree = 11`), verified live;
   - Hiding `< 500 KiB` `F9 02` `.ixffi` for `ixmp_addmul1_adx` (`logDegree = 11`), verified live;
4. **All 6/6 (+ bonus proof-body tamper = 7/7) live fail-closed tamper rejections**:
   (1) header-only 141 B envelope, (2) pinned VK mismatch (header & VK bytes),
   (3) code tamper (raw & re-hashed), (4) spec tamper, (5) policy violation (ISA & ZK),
   (6) unsafe CFG (`syscall`), (7) 1-byte flip inside the real `F9 02` STARK proof body;
5. **Live static W^X `ET_EXEC` ELF64 linking & native x86-64 execution**:
   links a caller `.o` + verified `ixmp_add_n.ixffi` + verified `ixmp_addmul1_adx.ixffi`
   via `linkVerifiedAccFfi` into a seccomp-confined static W^X ELF64, executes it LIVE,
   and verifies exact multi-limb carry-propagated + ADX/BMI2 output `203309002307` and `rc = 0`!
-/

namespace IxCCArgumentTests.AccFfiMain

open Ix.Cert.V7
open IxCC.Argument.V10
open IxCC.Argument.AccFfi
open IxCC.Argument.AccFfi.IxmpWitness
open IxCC.X86
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.AddMulKernels
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Prover
open Cryptix.Ntt.Goldilocks
open Cryptix.Merkle.Blake2b8Way

/-! ## 1. Canonical 3-Column LogUp Claim-Binding Circuit & Verifying Key (`v7SystemDec`) -/

/-- Minimal 3-column LogUp claim-binding circuit (`[idx, limbVal, mult]`, 1 lookup `(0, 1)`
with multiplicity `2`, `maxConstraintDegree = 2`).
Rows `0..15` send `(i, limb_i)` with multiplicity `-1`, balancing all 16 `u32` LE limbs of
`claim.digest64` in `accFfiStatementClaims claim.digest64`! -/
def accFfiKeyCircuit : KeyCircuit :=
  let nodes : Array (Node Goldilocks) := #[
    .var ⟨.main, false, 0⟩,
    .var ⟨.main, false, 1⟩,
    .var ⟨.main, false, 2⟩
  ]
  let lk : Lookup := { multiplicity := 2, args := #[0, 1] }
  { mainWidth := 3
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 3
    graph := { nodes, zeros := #[], lookups := #[lk] } }

/-- Serialize `accFfiKeyCircuit` + `params` into canonical `v7` verifying-key bytes accepted
directly by `IxCC.Argument.V10.v7SystemDec params`. -/
def encodeAccFfiShrinkerVk (params : V7Params) : ByteArray :=
  let kp : KeyParams :=
    { logBlowup := params.logBlowup
      capHeight := params.capHeight
      logFinalPolyLen := params.logFinalPolyLen
      maxLogArity := params.maxLogArity
      numQueries := params.numQueries
      commitPowBits := params.commitPowBits
      queryPowBits := params.queryPowBits
      stage1Pinning := false }
  let bodyList : List UInt8 :=
    Wire.encU16 7 ++ Wire.encU16 5 ++ Wire.encU16 1 ++
    List.replicate 64 (0 : UInt8) ++
    encKeyParams kp ++
    Wire.encU16 1 ++ encKeyCircuit accFfiKeyCircuit ++
    Wire.encU8 0 ++ Wire.encU16 0xFFFF
  ByteArray.mk bodyList.toArray

/-- Build the `2^k`-row main trace witness balancing all 16 claims of `accFfiStatementClaims`. -/
def accFfiClaimWitness (k : Nat) (claimDigest64 : ByteArray) : Array (Array UInt64) :=
  let n := 1 <<< k
  let limbs := digestBytesToGoldilocksLimbs claimDigest64
  let negOne := glNeg 1
  let (cIdx, cVal, cMult) :=
    (List.range 16).foldl
      (fun (acc : Array UInt64 × Array UInt64 × Array UInt64) i =>
        let (ci, cv, cm) := acc
        let limbVal := (limbs.getD i Goldilocks.zero).val
        (ci.setIfInBounds i i.toUInt64,
         cv.setIfInBounds i limbVal,
         cm.setIfInBounds i negOne))
      (Array.replicate n (0 : UInt64),
       Array.replicate n (0 : UInt64),
       Array.replicate n (0 : UInt64))
  #[cIdx, cVal, cMult]

/-! ## 2. 64-Thread Parallel 8-Way BLAKE2b-512 PoW Grinder & Pure-`v7`/`v7-zk` Prover -/

private def findLane8 (sqW0 : Vec8U64) (mask baseW : UInt64) : Option UInt64 :=
  if (sqW0.l0 &&& mask) == 0 && baseW < P64 then some baseW
  else if (sqW0.l1 &&& mask) == 0 && baseW + 1 < P64 then some (baseW + 1)
  else if (sqW0.l2 &&& mask) == 0 && baseW + 2 < P64 then some (baseW + 2)
  else if (sqW0.l3 &&& mask) == 0 && baseW + 3 < P64 then some (baseW + 3)
  else if (sqW0.l4 &&& mask) == 0 && baseW + 4 < P64 then some (baseW + 4)
  else if (sqW0.l5 &&& mask) == 0 && baseW + 5 < P64 then some (baseW + 5)
  else if (sqW0.l6 &&& mask) == 0 && baseW + 6 < P64 then some (baseW + 6)
  else if (sqW0.l7 &&& mask) == 0 && baseW + 7 < P64 then some (baseW + 7)
  else none

private def evalPowBatch8 (hPre : Digest64) (tLoPre tHiPre : UInt64) (tail : ByteArray)
    (tailPlus8 : Nat) (nextRound : UInt64) (squeezeInit : Digest64) (baseW : UInt64) : Vec8U64 :=
  let m0 := pushU64LE tail baseW
  let m1 := pushU64LE tail (baseW + 1)
  let m2 := pushU64LE tail (baseW + 2)
  let m3 := pushU64LE tail (baseW + 3)
  let m4 := pushU64LE tail (baseW + 4)
  let m5 := pushU64LE tail (baseW + 5)
  let m6 := pushU64LE tail (baseW + 6)
  let m7 := pushU64LE tail (baseW + 7)
  let b0 := Block8Way.pack
    (Blake2b.bytesBlock m0 0) (Blake2b.bytesBlock m1 0) (Blake2b.bytesBlock m2 0) (Blake2b.bytesBlock m3 0)
    (Blake2b.bytesBlock m4 0) (Blake2b.bytesBlock m5 0) (Blake2b.bytesBlock m6 0) (Blake2b.bytesBlock m7 0)
  let newState8 :=
    if tailPlus8 ≤ 128 then
      let (tLoF, tHiF) := Blake2b.addCounter tLoPre tHiPre tailPlus8.toUInt64
      compress8Way (Digest8Way.splat hPre) b0 (Vec8U64.splat tLoF) (Vec8U64.splat tHiF) true
    else
      let (tLo1, tHi1) := Blake2b.addCounter tLoPre tHiPre 128
      let hMid := compress8Way (Digest8Way.splat hPre) b0
        (Vec8U64.splat tLo1) (Vec8U64.splat tHi1) false
      let (tLo2, tHi2) := Blake2b.addCounter tLo1 tHi1 (tailPlus8 - 128).toUInt64
      let b1 := Block8Way.pack
        (Blake2b.bytesBlock m0 128) (Blake2b.bytesBlock m1 128) (Blake2b.bytesBlock m2 128) (Blake2b.bytesBlock m3 128)
        (Blake2b.bytesBlock m4 128) (Blake2b.bytesBlock m5 128) (Blake2b.bytesBlock m6 128) (Blake2b.bytesBlock m7 128)
      compress8Way hMid b1 (Vec8U64.splat tLo2) (Vec8U64.splat tHi2) true
  let z := Vec8U64.splat 0
  let sqBlk : Block8Way :=
    ⟨Vec8U64.splat nextRound,
     newState8.w0, newState8.w1, newState8.w2, newState8.w3,
     newState8.w4, newState8.w5, newState8.w6, newState8.w7,
     z, z, z, z, z, z, z⟩
  let sqOut := compress8Way (Digest8Way.splat squeezeInit) sqBlk
    (Vec8U64.splat 80) (Vec8U64.splat 0) true
  sqOut.w0

/-- Multi-threaded 8-way BLAKE2b-512 PoW grinder over `numWorkers` parallel `IO.asTask`
threads with shared early-termination `IO.Ref (Option UInt64)`. Validated through
`v7Challenger.checkWitness` before returning. -/
def grindPowParallel (st : V7ProverTranscript) (bits : Nat) (numWorkers : Nat := 48) :
    IO (Option (Goldilocks × V7ProverTranscript)) := do
  if st.exhausted then return none
  if bits == 0 then return some (Goldilocks.zero, st)
  if bits ≥ 64 then return none
  let c := st.inner
  let nextRound := c.round + 1
  let pfx := (pushDigest64 (pushU64LE ByteArray.empty nextRound) c.state) ++ c.pending
  let fullBlocks := pfx.size / 128
  let (hPre, tLoPre, tHiPre) :=
    Blake2b.chainBlocks c.absorbDomain.initState (fun i => Blake2b.bytesBlock pfx (128 * i)) 0 0 0 fullBlocks
  let tail := pfx.extract (128 * fullBlocks) pfx.size
  let tailPlus8 := tail.size + 8
  let squeezeInit := c.squeezeDomain.initState
  let mask : UInt64 := (1 <<< bits.toUInt64) - 1
  let foundRef ← IO.mkRef (none : Option UInt64)
  let chunkPerWorker : Nat := 4000000 -- 4M batches × 8 = 32M candidates/worker × 48 = 1.5B (~5.7× 2^28)
  let checkInterval : Nat := 4096
  let mut tasks : Array (Task (Except IO.Error (Option UInt64))) := #[]
  for tid in [:numWorkers] do
    let startW : UInt64 := (tid * chunkPerWorker * 8).toUInt64
    let t ← IO.asTask (prio := .dedicated) do
      let mut w := startW
      for b in [:chunkPerWorker] do
        if b % checkInterval == 0 then
          if (← foundRef.get).isSome then
            return none
        let w0s := evalPowBatch8 hPre tLoPre tHiPre tail tailPlus8 nextRound squeezeInit w
        match findLane8 w0s mask w with
        | some hit =>
          foundRef.modify fun cur => match cur with | some prev => some prev | none => some hit
          return some hit
        | none =>
          w := w + 8
      return none
    tasks := tasks.push t
  let mut winner : Option UInt64 := none
  for t in tasks do
    match (← IO.wait t) with
    | .ok (some w) =>
      if winner.isNone then winner := some w
    | _ => pure ()
  match winner with
  | none => return none
  | some w =>
    if h : w < P64 then
      let gw : Goldilocks := ⟨w, h⟩
      let (ok, st') := v7Challenger.checkWitness st bits gw
      if ok then return some (gw, st') else return none
    else return none

private def cumLogArityLocal (arities : List Nat) (round : Nat) : Nat :=
  (arities.take round).foldl (· + ·) 0

private def combineNextRoLocal (folded roNext : Array GoldilocksExt5)
    (beta : GoldilocksExt5) (logArity : Nat) : Array GoldilocksExt5 :=
  let factor := Ext5U64.ofExt5 (fieldPowTwo beta logArity)
  Array.ofFn (n := folded.size) fun g =>
    let f := Ext5U64.ofExt5 (folded.getD g.val GoldilocksExt5.zero)
    let r := Ext5U64.ofExt5 (roNext.getD g.val GoldilocksExt5.zero)
    (f.add (factor.mul r)).toExt5

private def extractSibsLocal (fullRow : Array GoldilocksExt5) (arity idxInGroup : Nat) :
    Array GoldilocksExt5 :=
  Id.run do
    let mut acc : Array GoldilocksExt5 := Array.mkEmpty (arity - 1)
    for j in [:arity] do
      if j != idxInGroup then
        acc := acc.push (fullRow.getD j GoldilocksExt5.zero)
    return acc

private def flattenExt5ChunksLocal (chunks : Array (Array GoldilocksExt5)) (degLen : Nat) :
    Array (Array UInt64) :=
  chunks.foldl (fun acc ch =>
    let c0 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c0.val
    let c1 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c1.val
    let c2 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c2.val
    let c3 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c3.val
    let c4 := Array.ofFn (n := degLen) fun j => (ch.getD j.val GoldilocksExt5.zero).c4.val
    ((((acc.push c0).push c1).push c2).push c3).push c4) #[]

private def blindQuotientChunksLocal (chunks : Array (Array GoldilocksExt5)) (k : Nat)
    (rng : Csprng) : Csprng × Array (Array GoldilocksExt5) := Id.run do
  let n := 1 <<< k
  let m := chunks.size
  let mut r := rng
  let mut masks : Array (Array GoldilocksExt5) := #[]
  for _ in [:m - 1] do
    let mut mask : Array GoldilocksExt5 := Array.mkEmpty n
    for _ in [:n] do
      let (r', e) := r.nextExt5
      r := r'
      mask := mask.push e
    masks := masks.push mask
  let blinded := Array.ofFn (n := m) fun i =>
    let ci := chunks[i]
    let hiMask := if i.val + 1 < m then some (masks.getD i.val #[]) else none
    let loMask := if 0 < i.val then some (masks.getD (i.val - 1) #[]) else none
    let loPart : Array GoldilocksExt5 := Array.ofFn (n := n) fun j =>
      let v := ci.getD j.val GoldilocksExt5.zero
      match loMask with
      | some lm => v.sub (lm.getD j.val GoldilocksExt5.zero)
      | none => v
    let hiPart : Array GoldilocksExt5 := Array.ofFn (n := n) fun j =>
      match hiMask with
      | some hm => hm.getD j.val GoldilocksExt5.zero
      | none => GoldilocksExt5.zero
    loPart ++ hiPart
  return (r, blinded)

private structure ParCommitResult where
  commitRoots : Array Digest64
  commitPowWitnesses : Array Goldilocks
  commitTrees : Array Ext5ProverData
  finalPoly : Array GoldilocksExt5
  queryPowWitness : Goldilocks
  indices : Array Nat
  rng : Csprng

private def runCommitAndQueryPar (mode : V7Mode) (params : FriParams)
    (shape : ClaimShape) (arities : List Nat) (batches : Array CommittedPolyBatch)
    (points values : Array GoldilocksExt5) (st : V7ProverTranscript) (rng : Csprng) :
    IO (Option ParCommitResult) := do
  let n := Fri.logMaxHeight params.logBlowup shape
  let rounds := arities.length
  let (sched, st1) := TensorSchedule.sample v7Challenger st (Fri.maxWidth shape)
    (Fri.maxOpeningsPerHeight params.logBlowup shape)
  let ros : Array (Option (Array GoldilocksExt5)) :=
    Array.ofFn (n := rounds + 1) fun r =>
      let j := cumLogArityLocal arities r.val
      let ops := Fri.levelOpenings params.logBlowup shape n j
      computeReducedOpeningAtLevel batches n j ops sched points values
  let some initEval := ros.getD 0 none | return none
  let mut cur := initEval
  let mut roots : Array Digest64 := #[]
  let mut pows : Array Goldilocks := #[]
  let mut trees : Array Ext5ProverData := #[]
  let mut curSt := st1
  let mut curRng := rng
  let mut cum := 0
  let mut roundIdx := 0
  for a in arities do
    let arity := 1 <<< a
    let curH := n - cum
    let nextH := curH - a
    let mat := Ext5Matrix.ofFlatExt5 nextH arity cur
    let (root, tree, rng1) :=
      match mode with
      | .transparent =>
        let (r, t) := commitExt5Transparent #[mat]
        (r, t, curRng)
      | .zk =>
        let (rng', seed) := curRng.nextSeed32
        let (r, t) := commitExt5Zk #[mat] seed
        (r, t, rng')
    let stObs := v7Challenger.observe curSt (.digest root)
    let some (w, stPow) ← grindPowParallel stObs params.commitPowBits | return none
    let (beta, stBeta) := v7Challenger.sampleExt stPow
    let folded := foldMultiArityRound cur curH a beta
    let nextCur :=
      match ros.getD (roundIdx + 1) none with
      | some roNext => combineNextRoLocal folded roNext beta a
      | none => folded
    roots := roots.push root
    pows := pows.push w
    trees := trees.push tree
    cur := nextCur
    curSt := stBeta
    curRng := rng1
    cum := cum + a
    roundIdx := roundIdx + 1
  let allFinalCoeffs := ext5InttBitRev cur params.logFinalHeight
  let finalPoly := allFinalCoeffs.extract 0 params.finalPolyLen
  let stAfterFinal := v7Challenger.observeAll curSt (Fri.finalMessageMulti arities finalPoly)
  let some (queryPowWitness, stAfterQueryPow) ← grindPowParallel stAfterFinal params.queryPowBits
    | return none
  let indices := (v7Challenger.sampleIndices n params.numQueries stAfterQueryPow).toArray
  return some {
    commitRoots := roots, commitPowWitnesses := pows, commitTrees := trees,
    finalPoly, queryPowWitness, indices, rng := curRng
  }

/-- Build a genuine 128-bit CDHZ25 transparent `F9 00` (`v7-128`) STARK envelope for `claim`. -/
def proveAccFfiV7Envelope (params : V7Params) (sys : System Goldilocks Digest64)
    (vkDigest64 : Ix.Crypto.Blake2b512.Digest64) (claim : AccFfiClaim) (logDeg : Nat) :
    IO (Except String ByteArray) := do
  let claimDigBytes := claim.digest64
  let some claimDig := Ix.Crypto.Blake2b512.Digest64.ofBytes? claimDigBytes
    | return .error "claim digest64 conversion failed"
  let hdr : V7Header :=
    { zk := false
      extDegree := .fp5
      fixedOuterShape := false
      saltBytes := 0
      params
      shrinkerVkDigest64 := vkDigest64
      claimDigest64 := claimDig }
  let hdrBytes ← match hdr.encode with
    | .ok bs => pure bs
    | .error e => return .error (headerErrorMsg e)
  let claims := accFfiStatementClaims claimDigBytes
  let init : V7ProverTranscript :=
    V7ProverTranscript.initV7Single (accFfiStarkSeed hdr claimDigBytes)
  let mainCols := accFfiClaimWitness logDeg claimDigBytes
  let stage1Batch := commitTraceBatchTransparent sys.fri.logBlowup #[(logDeg, mainCols)]
  let dummyFri : V7FriProof :=
    { commitPhaseCommits := #[], commitPowWitnesses := #[], inputOpenings := #[],
      commitPhaseOpenings := #[], finalPoly := #[], queryPowWitness := Goldilocks.zero }
  let stub : V7StarkProof :=
    { active := #[true], stage1Commit := stage1Batch.root, stage2Commit := default,
      quotientCommit := default, intermediateAccumulators := #[], logDegrees := #[logDeg],
      quotientOpened := #[], preprocessedOpened := #[], stage1Opened := #[],
      stage2Opened := #[], openingProof := dummyFri }
  let st1 := v7Challenger.observeAll init (Stark.firstMessage sys stub claims)
  let (beta, gamma, st2) := Stark.lookupChallenges v7Challenger st1
  let (accOk, acc0) := Stark.claimsAccumulator beta gamma claims
  if !accOk then return .error "claimsAccumulator rejected"
  let c := sys.circuits[0]!
  let some (s2Cols, accOut) := buildStage2Trace c logDeg #[] mainCols beta gamma acc0
    | return .error "buildStage2Trace failed"
  let stage2Batch := commitTraceBatchTransparent sys.fri.logBlowup #[(logDeg, s2Cols)]
  let interAccs := #[accOut]
  let st3 := v7Challenger.observeAll st2 (.digest stage2Batch.root :: interAccs.toList.map .ext)
  let (alpha, st4) := v7Challenger.sampleExt st3
  let mainCoeffs := (stage1Batch.polys[0]!).colCoeffs
  let s2Coeffs := (stage2Batch.polys[0]!).colCoeffs
  let qChunks := computeQuotientChunks c logDeg c.quotientDegree #[] mainCoeffs s2Coeffs
    beta gamma acc0 accOut alpha
  let quotientBatch := commitCoeffsBatchTransparent sys.fri.logBlowup
    #[(logDeg, flattenExt5ChunksLocal qChunks (1 <<< logDeg))]
  let st5 := v7Challenger.observe st4 (.digest quotientBatch.root)
  let (zeta, st6) := v7Challenger.sampleExt st5
  if zeta == GoldilocksExt5.zero then return .error "zeta == 0"
  let nextZeta := Stark.nextPoint (F := Goldilocks) logDeg zeta
  let pm1 := stage1Batch.polys[0]!
  let pm2 := stage2Batch.polys[0]!
  let pmQ := quotientBatch.polys[0]!
  let partialProof : V7StarkProof :=
    { active := #[true]
      stage1Commit := stage1Batch.root
      stage2Commit := stage2Batch.root
      quotientCommit := quotientBatch.root
      intermediateAccumulators := interAccs
      logDegrees := #[logDeg]
      quotientOpened := #[#[pmQ.evalAt zeta]]
      preprocessedOpened := #[]
      stage1Opened := #[#[pm1.evalAt zeta, pm1.evalAt nextZeta]]
      stage2Opened := #[#[pm2.evalAt zeta, pm2.evalAt nextZeta]]
      openingProof := dummyFri }
  let batches : Array CommittedPolyBatch := #[stage1Batch, stage2Batch, quotientBatch]
  let openClaims := Stark.openingClaims sys partialProof zeta
  let shape := Fri.claimShape openClaims
  let points := Fri.claimPoints openClaims
  let values := Fri.claimValues openClaims
  let n := Fri.logMaxHeight sys.fri.logBlowup shape
  let arities := Fri.scheduleOfShape sys.fri shape
  let stVal := v7Challenger.observeAll st6 (values.toList.map .ext)
  let some res ← runCommitAndQueryPar .transparent sys.fri shape arities batches
      points values stVal (Csprng.init ByteArray.empty)
    | return .error "parallel FRI proving (v7) failed"
  let inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest64)) :=
    Array.ofFn (n := batches.size) fun b =>
      let batch := batches[b]
      let shift := n - batch.proverData.tree.topLogHeight
      let bIdx := res.indices.map (· >>> shift)
      openBaseTransparent batch.proverData bIdx
  let commitPhaseOpenings : Array (CommitPhaseStep GoldilocksExt5 (PrunedPaths Digest64)) :=
    Array.ofFn (n := arities.length) fun i =>
      let a := arities.getD i.val 1
      let arity := 1 <<< a
      let cum := cumLogArityLocal arities i.val
      let cumNext := cum + a
      let rIdx := res.indices.map (· >>> cumNext)
      let tree := res.commitTrees.getD i.val default
      let (opened, openingProof) := openExt5Transparent tree rIdx
      let siblingValues : Array (Array GoldilocksExt5) :=
        Array.ofFn (n := sys.fri.numQueries) fun t =>
          let fullRow := (opened.getD t.val #[]).getD 0 #[]
          let idxInGroup := (res.indices.getD t.val 0 >>> cum) % arity
          extractSibsLocal fullRow arity idxInGroup
      { logArity := a, siblingValues, openingProof }
  let proof : V7StarkProof := {
    partialProof with
    openingProof := {
      commitPhaseCommits := res.commitRoots
      commitPowWitnesses := res.commitPowWitnesses
      inputOpenings
      commitPhaseOpenings
      finalPoly := res.finalPoly
      queryPowWitness := res.queryPowWitness
    }
  }
  let proofBody := WireV7.putShardProofWith WireV7.putPrunedPaths64 ByteArray.empty proof
  return .ok (hdrBytes ++ proofBody)

/-- Build a genuine 128-bit CDHZ25 hiding `F9 02` (`v7-128-zk`, `< 500 KiB`) STARK envelope
for `claim` with degree-doubling witness blinding, telescoping quotient blinding, randomizer
polynomial `R(X)`, and 64-byte keyed Merkle leaf salts. -/
def proveAccFfiV7ZkEnvelope (params : V7Params) (sys : System Goldilocks Digest64)
    (vkDigest64 : Ix.Crypto.Blake2b512.Digest64) (claim : AccFfiClaim)
    (logDeg : Nat) (rngSeed : ByteArray) : IO (Except String ByteArray) := do
  let claimDigBytes := claim.digest64
  let some claimDig := Ix.Crypto.Blake2b512.Digest64.ofBytes? claimDigBytes
    | return .error "claim digest64 conversion failed"
  let hdr : V7Header :=
    { zk := true
      extDegree := .fp5
      fixedOuterShape := true
      saltBytes := zkLeafSaltBytes.toUInt8
      params
      shrinkerVkDigest64 := vkDigest64
      claimDigest64 := claimDig }
  let hdrBytes ← match hdr.encode with
    | .ok bs => pure bs
    | .error e => return .error (headerErrorMsg e)
  let hp : HidingParams := HidingParams.ofFri sys.fri 5 32
  let claims := accFfiStatementClaims claimDigBytes
  let init : V7ProverTranscript :=
    V7ProverTranscript.initV7ZkSingle (accFfiStarkSeed hdr claimDigBytes)
  let mainCols := accFfiClaimWitness logDeg claimDigBytes
  let rng0 := Csprng.init rngSeed 1
  let (rng2, stage1Batch) := commitTraceBatchZk sys.fri.logBlowup rng0 #[(logDeg, mainCols)]
  let dummyFri : V7ZkFriProof :=
    { commitPhaseCommits := #[], commitPowWitnesses := #[], inputOpenings := #[],
      commitPhaseOpenings := #[], finalPoly := #[], queryPowWitness := Goldilocks.zero }
  let stub : V7ZkStarkProof :=
    { active := #[true], stage1Commit := stage1Batch.root, stage2Commit := default,
      quotientCommit := default, intermediateAccumulators := #[], logDegrees := #[logDeg],
      quotientOpened := #[], preprocessedOpened := #[], stage1Opened := #[],
      stage2Opened := #[], openingProof := dummyFri }
  let st1 := v7Challenger.observeAll init (Stark.firstMessage sys stub claims)
  let (beta, gamma, st2) := Stark.lookupChallenges v7Challenger st1
  let (accOk, acc0) := Stark.claimsAccumulator beta gamma claims
  if !accOk then return .error "claimsAccumulator rejected (zk)"
  let c := sys.circuits[0]!
  let some (s2Cols, accOut) := buildStage2Trace c logDeg #[] mainCols beta gamma acc0
    | return .error "buildStage2Trace failed (zk)"
  let (rng4, stage2Batch) := commitTraceBatchZk sys.fri.logBlowup rng2 #[(logDeg, s2Cols)]
  let interAccs := #[accOut]
  let st3 := v7Challenger.observeAll st2 (.digest stage2Batch.root :: interAccs.toList.map .ext)
  let (alpha, st4) := v7Challenger.sampleExt st3
  let mainCoeffs := (stage1Batch.polys[0]!).colCoeffs
  let s2Coeffs := (stage2Batch.polys[0]!).colCoeffs
  let rawChunks := computeQuotientChunks c logDeg c.zkSlices #[] mainCoeffs s2Coeffs
    beta gamma acc0 accOut alpha
  let (rng5, blindedChunks) := blindQuotientChunksLocal rawChunks logDeg rng4
  let qFlatCols := flattenExt5ChunksLocal blindedChunks (1 <<< (logDeg + 1))
  let mut rngR := rng5
  let mut randCols : Array (Array UInt64) := #[]
  for _ in [:hp.randomizerWidth] do
    let (r', col) := rngR.nextGoldilocksArray (1 <<< (logDeg + 1))
    rngR := r'
    randCols := randCols.push col
  let (rng6, qSaltSeed) := rngR.nextSeed32
  let quotientBatch := commitCoeffsBatchZk sys.fri.logBlowup qSaltSeed
    #[(logDeg + 1, qFlatCols), (logDeg + 1, randCols)]
  let st5 := v7Challenger.observe st4 (.digest quotientBatch.root)
  let (zeta, st6) := v7Challenger.sampleExt st5
  if zeta == GoldilocksExt5.zero then return .error "zeta == 0 (zk)"
  let nextZeta := Stark.nextPoint (F := Goldilocks) logDeg zeta
  let pm1 := stage1Batch.polys[0]!
  let pm2 := stage2Batch.polys[0]!
  let pmQ := quotientBatch.polys[0]!
  let pmR := quotientBatch.polys[1]!
  let partialProof : V7ZkStarkProof :=
    { active := #[true]
      stage1Commit := stage1Batch.root
      stage2Commit := stage2Batch.root
      quotientCommit := quotientBatch.root
      intermediateAccumulators := interAccs
      logDegrees := #[logDeg]
      quotientOpened := #[#[pmQ.evalAt zeta], #[pmR.evalAt zeta]]
      preprocessedOpened := #[]
      stage1Opened := #[#[pm1.evalAt zeta, pm1.evalAt nextZeta]]
      stage2Opened := #[#[pm2.evalAt zeta, pm2.evalAt nextZeta]]
      openingProof := dummyFri }
  let batches : Array CommittedPolyBatch := #[stage1Batch, stage2Batch, quotientBatch]
  let openClaims := Stark.openingClaimsZk sys partialProof zeta
  let shape := Fri.claimShape openClaims
  let points := Fri.claimPoints openClaims
  let values := Fri.claimValues openClaims
  let n := Fri.logMaxHeight sys.fri.logBlowup shape
  let arities := Fri.scheduleOfShape sys.fri shape
  let stVal := v7Challenger.observeAll st6 (values.toList.map .ext)
  let some res ← runCommitAndQueryPar .zk sys.fri shape arities batches
      points values stVal rng6
    | return .error "parallel FRI proving (v7-zk) failed"
  let inputOpenings :
      Array (BatchOpening Goldilocks (HidingMultiProof Salt64 (PrunedPaths Digest64))) :=
    Array.ofFn (n := batches.size) fun b =>
      let batch := batches[b]
      let shift := n - batch.proverData.tree.topLogHeight
      let bIdx := res.indices.map (· >>> shift)
      openBaseZk batch.proverData bIdx
  let commitPhaseOpenings :
      Array (CommitPhaseStep GoldilocksExt5 (HidingMultiProof Salt64 (PrunedPaths Digest64))) :=
    Array.ofFn (n := arities.length) fun i =>
      let a := arities.getD i.val 1
      let arity := 1 <<< a
      let cum := cumLogArityLocal arities i.val
      let cumNext := cum + a
      let rIdx := res.indices.map (· >>> cumNext)
      let tree := res.commitTrees.getD i.val default
      let (opened, openingProof) := openExt5Zk tree rIdx
      let siblingValues : Array (Array GoldilocksExt5) :=
        Array.ofFn (n := sys.fri.numQueries) fun t =>
          let fullRow := (opened.getD t.val #[]).getD 0 #[]
          let idxInGroup := (res.indices.getD t.val 0 >>> cum) % arity
          extractSibsLocal fullRow arity idxInGroup
      { logArity := a, siblingValues, openingProof }
  let proof : V7ZkStarkProof := {
    partialProof with
    openingProof := {
      commitPhaseCommits := res.commitRoots
      commitPowWitnesses := res.commitPowWitnesses
      inputOpenings
      commitPhaseOpenings
      finalPoly := res.finalPoly
      queryPowWitness := res.queryPowWitness
    }
  }
  let proofBody := WireV7.putShardProofWith WireV7.putHidingPaths64 ByteArray.empty proof
  return .ok (hdrBytes ++ proofBody)

/-! ## 3. Caller Relocatable `.o` Calling Real Verified `ixmp_add_n` & `ixmp_addmul1_adx` -/

private def encRows (rows : List (Op × List Arg)) : ByteArray :=
  ByteArray.mk (Encode.encodeRowsList rows).toArray

private def callPlaceholder : ByteArray :=
  ByteArray.mk #[0xE8, 0x00, 0x00, 0x00, 0x00]

private def mOff (base : GPR) (disp : Int32) : Arg :=
  .mem { base := some base, index := none, scale := .one, displacement := disp.toUInt32 }

/-- Build a minimal self-contained relocatable ELF64 `.o` exporting `cx_init` and
`cx_acc_ffi_demo`, with two `R_X86_64_PC32` relocations calling `"ixmp_add_n"` and
`"ixmp_addmul1_adx"`.
Computes:
  1. `a = [0xFFFFFFFFFFFFFFF0, 0xFFFFFFFFFFFFFFFF, 5, 1]`, `b = [23, 0, 3, 2]`
  2. `ixmp_add_n(dst, a, b, 4)` -> `dst = [7, 0, 9, 3]`, `carry = 0`
  3. `ixmp_addmul1_adx(dst, b, 4, 100)` -> `dst = [2307, 0, 309, 203]`, `carry = 0`
  4. Checksum `dst[0] + 10^4*dst[1] + 10^6*dst[2] + 10^9*dst[3] + 10^12*carry = 203309002307`
  5. Tagged `.nat` result in `rdx = 2 * 203309002307 + 1`, status `rax = 0`. -/
def buildCallerObject : Except ELF.Error ByteArray :=
  -- Block 0: cx_init(rdi, rsi, rdx) -> xor eax, eax; ret (padded to 16 B)
  let initCode := encRows [
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    (Op.retZO, [])
  ]
  let initPadded := initCode ++ ByteArray.mk (Array.replicate (16 - initCode.size) 0x90)
  let demoOff := initPadded.size -- 16
  -- Part 1: save rbx (aligns rsp to 0 mod 16!), load inputs a[0..3] & b[0..3], setup args for ixmp_add_n
  let part1 := encRows [
    ({ mn := .push, w := .w64, form := .O }, [.reg .rbx]),
    ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbx, .reg .rdi]),
    -- a[0..3] at [rbx + 0x100 .. 0x118]
    ({ mn := .mov, w := .w64, form := .OI }, [.reg .rax, .imm 0xFFFFFFFFFFFFFFF0]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x100, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .OI }, [.reg .rax, .imm 0xFFFFFFFFFFFFFFFF]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x108, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 5]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x110, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 1]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x118, .reg .rax]),
    -- b[0..3] at [rbx + 0x120 .. 0x138]
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 23]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x120, .reg .rax]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x128, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 3]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x130, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 2]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x138, .reg .rax]),
    -- args for ixmp_add_n(dst=rbx+0x140, a=rbx+0x100, b=rbx+0x120, n=4)
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, mOff .rbx 0x140]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, mOff .rbx 0x100]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x120]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 4])
  ]
  let callAddDispOff := demoOff + part1.size + 1
  -- Part 2: setup args for ixmp_addmul1_adx(dst=rbx+0x140, a=rbx+0x120, n=4, m=100)
  let part2 := encRows [
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, mOff .rbx 0x140]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, mOff .rbx 0x120]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rdx, .imm 4]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 100])
  ]
  let callAm1DispOff := demoOff + part1.size + 5 + part2.size + 1
  -- Part 3: compute checksum across all 4 limbs + carry_out, tag as (2*n+1) in rdx, rax=0, pop rbx, ret
  let part3 := encRows [
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x140]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9, mOff .rbx 0x148]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 10000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r9, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r9]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, mOff .rbx 0x150]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 1000000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r10, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r10]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r11, mOff .rbx 0x158]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 1000000000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r11, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r11]),
    ({ mn := .mov, w := .w64, form := .OI }, [.reg .rcx, .imm 1000000000000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .rax, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rax]),
    -- tag rdx := 2 * rdx + 1
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rdx]),
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rdx, .imm 1]),
    -- status rax := 0, restore rbx, return
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .pop, w := .w64, form := .O }, [.reg .rbx]),
    (Op.retZO, [])
  ]
  let text := initPadded ++ part1 ++ callPlaceholder ++ part2 ++ callPlaceholder ++ part3
  let provHash := IxCC.Crypto.B2M16.AddressV1.b2m16Pure "acc-ffi.demo.caller".toUTF8
  ELF.write {
    encoded := {
      text
      blockOffsets := #[0, demoOff]
      relocations := #[
        { offset := callAddDispOff, symbol := "ixmp_add_n", addend := -4 },
        { offset := callAm1DispOff, symbol := "ixmp_addmul1_adx", addend := -4 }
      ]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_acc_ffi_demo", 1)]
    provenance := .ixir2 { hash := provHash.hash, hash_size := IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _ }
  }

/-! ## 4. Helpers & Live Test Runner (`main`) -/

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set! idx (bs[idx] ^^^ 0x01)
  else bs

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL: {label}"
  IO.println s!"  [PASS] {label}"

private def expectAccErr (r : Except AccFfiError VerifiedAccFfi) (exp : AccFfiError) : Bool :=
  match r with
  | .error e => e == exp
  | .ok _ => false

private def fmtAccRes (r : Except AccFfiError VerifiedAccFfi) : String :=
  match r with
  | .error e => reprStr e
  | .ok _ => "ok"

def runAll : IO Unit := do
  IO.println "=== Argument-Carrying FFI (`AccFfi`) Live Xeon End-to-End Suite ==="

  -- 1. Codec round-trip & disjointness on all 4 real IxMP claims
  IO.println "\n[1/5] Canonical Codec & Disjointness Checks:"
  let allClaims := [
    ("ixmp_add_n", mkIxmpAddNClaim),
    ("ixmp_sub_n", mkIxmpSubNClaim),
    ("ixmp_addmul1_adx", mkIxmpAddMul1Claim),
    ("ixmp_addmul2_adx", mkIxmpAddMul2Claim)
  ]
  for (name, c) in allClaims do
    let enc := encodeAccFfiClaim c
    assertTrue s!"claim round-trip ({name}, {enc.size} B)" (decodeAccFfiClaim enc == .ok c)
    assertTrue s!"claim disjoint from Ix.Claim.de ({name})" (!(Ix.Claim.de enc).isOk)
    assertTrue s!"claim disjoint from UnifiedBinaryCertV1 ({name})"
      (!(IxCC.Recheck.BinaryCert.decodeUnifiedV1 enc).isOk)
    assertTrue s!"claim rejects trailing byte ({name})"
      (!(decodeAccFfiClaim (enc.push 0x00)).isOk)
    assertTrue s!"claim rejects truncation ({name})"
      (!(decodeAccFfiClaim (enc.extract 0 (enc.size - 1))).isOk)

  -- 2. checkCodeSafe on real Stage-1 IxMP kernels + negative controls
  IO.println "\n[2/5] Machine-Code Safety Validator (`checkCodeSafe`) on Stage-1 IxMP Kernels:"
  assertTrue s!"ixmp_add_n ({ixmp_add_n_bytes.size} B, ret@{addN_offRet}, Base ISA, 0B stack)"
    (checkCodeSafe ixmpAddNAbi addN_offRet ixmp_add_n_bytes)
  assertTrue s!"ixmp_sub_n ({ixmp_sub_n_bytes.size} B, ret@{subN_offRet}, Base ISA, 0B stack)"
    (checkCodeSafe ixmpSubNAbi subN_offRet ixmp_sub_n_bytes)
  assertTrue s!"ixmp_addmul1_adx ({ixmp_addmul1_adx_bytes.size} B, ret@{am1_offRet}, ADX/BMI2, 0B stack)"
    (checkCodeSafe ixmpAddMul1Abi am1_offRet ixmp_addmul1_adx_bytes)
  assertTrue s!"ixmp_addmul2_adx ({ixmp_addmul2_adx_bytes.size} B, ret@{am2_offRet}, ADX/BMI2, 48B stack)"
    (checkCodeSafe ixmpAddMul2Abi am2_offRet ixmp_addmul2_adx_bytes)
  assertTrue "negative: ixmp_addmul1_adx rejected under Base ISA"
    (!checkCodeSafe { ixmpAddMul1Abi with isaFeatureMask := isaMaskBase } am1_offRet ixmp_addmul1_adx_bytes)
  assertTrue "negative: ixmp_addmul2_adx rejected under 40B stack budget"
    (!checkCodeSafe { ixmpAddMul2Abi with maxStackBytes := 40 } am2_offRet ixmp_addmul2_adx_bytes)

  -- 3. Live 128-bit CDHZ25 Pure-v7 (F9 00) & < 500 KiB Pure-v7-zk (F9 02) STARK Proving + Verification
  IO.println "\n[3/5] Live 128-bit CDHZ25 Pure-v7 (`F9 00`) & Pure-v7-zk (`F9 02`) STARK Proving & Verification:"
  let params := ep1Lb4Params
  assertTrue "ep1Lb4Params satisfies meetsCdhz25Floor (128-bit PQ)" (meetsCdhz25Floor params)
  let vkBytes := encodeAccFfiShrinkerVk params
  let some sys := Decoder.run (v7SystemDec params) vkBytes
    | throw <| IO.userError "FAIL: v7SystemDec rejected accFfiShrinkerVk"
  let vkDigV7 := (v7VkDomain false).hashBytes vkBytes
  let vkDigZk := (v7VkDomain true).hashBytes vkBytes
  let some vkDigV7Ix := Ix.Crypto.Blake2b512.Digest64.ofBytes? vkDigV7.toBytes
    | throw <| IO.userError "FAIL: vkDigV7 conversion"
  let some vkDigZkIx := Ix.Crypto.Blake2b512.Digest64.ofBytes? vkDigZk.toBytes
    | throw <| IO.userError "FAIL: vkDigZk conversion"
  IO.println s!"  shrinker VK size = {vkBytes.size} B, minZkLogDegree = {minZkLogDegree params.numQueries 5 params.maxLogArity}"

  -- 3a. Transparent F9 00 (v7-128) proof for ixmp_sub_n (logDegree = 8)
  let t0 ← IO.monoMsNow
  let envSubV7 ← match (← proveAccFfiV7Envelope params sys vkDigV7Ix mkIxmpSubNClaim 8) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveAccFfiV7Envelope (ixmp_sub_n): {e}"
  let t1 ← IO.monoMsNow
  let artSubV7 : AccFfiArtifact :=
    { claim := mkIxmpSubNClaim, codeBytes := ixmp_sub_n_bytes, starkEnvelope := envSubV7 }
  let artSubV7Bytes := encodeAccFfiArtifact artSubV7
  let polTrans : AccFfiPolicy :=
    { allowedIsaMask := isaMaskBase, maxStackBytes := 0, requireCt := true, requireZk := false }
  let tv0 ← IO.monoMsNow
  let verSub := verifyAccFfiArtifact vkDigV7.toBytes vkBytes polTrans artSubV7Bytes
  let tv1 ← IO.monoMsNow
  assertTrue s!"LIVE F9 00 (v7-128) ixmp_sub_n verified (env={envSubV7.size} B, prove={t1 - t0}ms, verify={tv1 - tv0}ms)"
    verSub.isOk
  assertTrue "F9 00 artifact disjoint from Ix.Claim.de & UnifiedBinaryCertV1"
    (!(Ix.Claim.de artSubV7Bytes).isOk && !(IxCC.Recheck.BinaryCert.decodeUnifiedV1 artSubV7Bytes).isOk)

  -- 3b. Hiding F9 02 (v7-128-zk, < 500 KiB) proof for ixmp_add_n (logDegree = 11)
  let t2 ← IO.monoMsNow
  let envAddZk ← match (← proveAccFfiV7ZkEnvelope params sys vkDigZkIx mkIxmpAddNClaim 11
      "acc-ffi-seed-add-n-v7-zk-00000001".toUTF8) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveAccFfiV7ZkEnvelope (ixmp_add_n): {e}"
  let t3 ← IO.monoMsNow
  let artAddZk : AccFfiArtifact :=
    { claim := mkIxmpAddNClaim, codeBytes := ixmp_add_n_bytes, starkEnvelope := envAddZk }
  let artAddZkBytes := encodeAccFfiArtifact artAddZk
  let polZk : AccFfiPolicy :=
    { allowedIsaMask := isaMaskAdxBmi2, maxStackBytes := 0, requireCt := true, requireZk := true }
  let tv2 ← IO.monoMsNow
  let verAdd := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk artAddZkBytes
  let tv3 ← IO.monoMsNow
  assertTrue s!"LIVE F9 02 (v7-128-zk) ixmp_add_n verified (env={envAddZk.size} B < 500 KiB, prove={t3 - t2}ms, verify={tv3 - tv2}ms)"
    (verAdd.isOk && envAddZk.size < 500 * 1024)

  -- 3c. Hiding F9 02 (v7-128-zk, < 500 KiB) proof for ixmp_addmul1_adx (logDegree = 11)
  let t4 ← IO.monoMsNow
  let envAm1Zk ← match (← proveAccFfiV7ZkEnvelope params sys vkDigZkIx mkIxmpAddMul1Claim 11
      "acc-ffi-seed-addmul1-v7-zk-00002".toUTF8) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveAccFfiV7ZkEnvelope (ixmp_addmul1_adx): {e}"
  let t5 ← IO.monoMsNow
  let artAm1Zk : AccFfiArtifact :=
    { claim := mkIxmpAddMul1Claim, codeBytes := ixmp_addmul1_adx_bytes, starkEnvelope := envAm1Zk }
  let artAm1ZkBytes := encodeAccFfiArtifact artAm1Zk
  let tv4 ← IO.monoMsNow
  let verAm1 := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk artAm1ZkBytes
  let tv5 ← IO.monoMsNow
  assertTrue s!"LIVE F9 02 (v7-128-zk) ixmp_addmul1_adx verified (env={envAm1Zk.size} B < 500 KiB, prove={t5 - t4}ms, verify={tv5 - tv4}ms)"
    (verAm1.isOk && envAm1Zk.size < 500 * 1024)

  -- 4. All 6/6 (+ bonus proof-body tamper = 7/7) Live Tamper Rejection Suite
  IO.println "\n[4/5] Fail-Closed Tamper Rejection Suite (6/6 required + STARK proof-body flip):"
  -- Tamper 1: header-only (141 B)
  let tHdrOnly := encodeAccFfiArtifact { artAddZk with starkEnvelope := envAddZk.extract 0 v7HeaderLen }
  let r1 := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tHdrOnly
  assertTrue s!"[1/6] header-only 141B envelope rejected ({fmtAccRes r1})"
    (expectAccErr r1 .missingStarkProofBody)

  -- Tamper 2: pinned VK mismatch (both expected digest flip & shrinkerVkBytes flip)
  let r2a := verifyAccFfiArtifact (flipByte vkDigZk.toBytes 0) vkBytes polZk artAddZkBytes
  let r2b := verifyAccFfiArtifact vkDigZk.toBytes (flipByte vkBytes 10) polZk artAddZkBytes
  assertTrue s!"[2/6] VK mismatch rejected (hdr={fmtAccRes r2a}, vkBytes={fmtAccRes r2b})"
    (expectAccErr r2a .headerVkMismatch && expectAccErr r2b .vkBytesDigestMismatch)

  -- Tamper 3: code tamper (raw code flip AND re-hashed code without re-proving)
  let badCode := flipByte ixmp_add_n_bytes 0
  let tCodeRaw := encodeAccFfiArtifact { artAddZk with codeBytes := badCode }
  let r3a := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tCodeRaw
  let rehashedClaim := { artAddZk.claim with codeHash64 := codeHash64Of ixmp_sub_n_bytes }
  let tCodeRehash := encodeAccFfiArtifact { artAddZk with claim := rehashedClaim, codeBytes := ixmp_sub_n_bytes }
  let r3b := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tCodeRehash
  assertTrue s!"[3/6] code tamper rejected (raw={fmtAccRes r3a}, rehashed={fmtAccRes r3b})"
    (expectAccErr r3a .codeHashMismatch && expectAccErr r3b .claimDigestMismatch)

  -- Tamper 4: spec tamper (flip 1 bit in specDigest)
  let badSpecAddr : Address := ⟨flipByte artAddZk.claim.specDigest.hash 0⟩
  let tSpec := encodeAccFfiArtifact { artAddZk with claim := { artAddZk.claim with specDigest := badSpecAddr } }
  let r4 := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tSpec
  assertTrue s!"[4/6] spec tamper rejected ({fmtAccRes r4})"
    (expectAccErr r4 .claimDigestMismatch)

  -- Tamper 5: policy violation (ISA policy rejects ADX/BMI2; ZK policy rejects F9 00)
  let r5a := verifyAccFfiArtifact vkDigZk.toBytes vkBytes { polZk with allowedIsaMask := isaMaskBase } artAm1ZkBytes
  let r5b := verifyAccFfiArtifact vkDigV7.toBytes vkBytes { polTrans with requireZk := true } artSubV7Bytes
  assertTrue s!"[5/6] policy violation rejected (isa={fmtAccRes r5a}, zk={fmtAccRes r5b})"
    (expectAccErr r5a .policyViolation && expectAccErr r5b .policyViolation)

  -- Tamper 6: unsafe CFG (`syscall; ret` with matching codeHash64)
  let unsafeCode : ByteArray := ByteArray.mk #[0x0F, 0x05, 0xC3]
  let unsafeClaim := { artAddZk.claim with codeHash64 := codeHash64Of unsafeCode, retOffset := 2 }
  let tUnsafe := encodeAccFfiArtifact { artAddZk with claim := unsafeClaim, codeBytes := unsafeCode }
  let r6 := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tUnsafe
  assertTrue s!"[6/6] unsafe CFG (syscall) rejected ({fmtAccRes r6})"
    (expectAccErr r6 .unsafeCode)

  -- Bonus 7: flip 1 byte inside the real F9 02 STARK proof body after byte 141
  let badEnv := flipByte envAddZk (v7HeaderLen + 200)
  let tProofFlip := encodeAccFfiArtifact { artAddZk with starkEnvelope := badEnv }
  let r7 := verifyAccFfiArtifact vkDigZk.toBytes vkBytes polZk tProofFlip
  assertTrue s!"[Bonus] 1-byte flip in real F9 02 STARK proof body rejected ({fmtAccRes r7})"
    (expectAccErr r7 .starkVerifyFailed)

  -- 5. Live End-to-End Static W^X ELF64 Linking & Native Execution on Xeon
  IO.println "\n[5/5] Live End-to-End Static W^X ELF64 Linking & Native x86-64 Execution:"
  let callerObj ← match buildCallerObject with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: buildCallerObject: {reprStr e}"
  let linkedExe ← match linkVerifiedAccFfi vkDigZk.toBytes vkBytes polZk callerObj
      [artAddZkBytes, artAm1ZkBytes] "cx_acc_ffi_demo" 0 .nat with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"FAIL: linkVerifiedAccFfi: {e.render}"
  let elfBytes := linkedExe.linked.bytes
  assertTrue s!"linked static W^X ELF64 emitted ({elfBytes.size} B, {linkedExe.verified.length} verified .ixffi kernels)"
    (elfBytes.size > 0 && linkedExe.verified.length == 2)
  let elfPath := System.FilePath.mk "/tmp/acc_ffi_live_demo_elf"
  try
    IO.FS.writeBinFile elfPath elfBytes
    let chmodOut ← IO.Process.output { cmd := "chmod", args := #["0755", elfPath.toString] }
    assertTrue "chmod +x succeeded" (chmodOut.exitCode == 0)
    let execOut ← IO.Process.output { cmd := elfPath.toString, args := #[] }
    let stdoutTrim := execOut.stdout.trimAscii.toString
    IO.println s!"  LIVE ELF64 stdout = \"{stdoutTrim}\", stderr = \"{execOut.stderr.trimAscii.toString}\", rc = {execOut.exitCode}"
    assertTrue "LIVE linked static W^X ELF64 executed real proved ixmp_add_n + ixmp_addmul1_adx with exact output 203309002307 & rc=0"
      (execOut.exitCode == 0 && stdoutTrim == "203309002307" && execOut.stderr.isEmpty)
  finally
    try IO.FS.removeFile elfPath catch _ => pure ()

  IO.println "\nALL AccFfi LIVE XEON CHECKS PASSED!"

end IxCCArgumentTests.AccFfiMain

def main : IO Unit := IxCCArgumentTests.AccFfiMain.runAll

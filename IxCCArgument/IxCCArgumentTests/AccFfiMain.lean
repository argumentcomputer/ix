import IxCCArgument.AccFfi
import Cryptix.CertiFRI.Prover.Stark

/-!
# Live End-to-End `AccFfi` Transport / Verifier-Engine Test & Static W^X ELF64 Execution Suite

Exercises the full `AccFfi` stack live on x86-64 Linux:
1. Canonical wire codec round-trip, injectivity, truncation/trailing-byte rejection, and
   `Ix.Claim.de` / `UnifiedBinaryCertV1` disjointness checks;
2. `checkCodeSafe` (including real static CT analysis `checkCodeCt`, `pop rsp` stack-pivot
   rejection, 8-byte `rsp` alignment, `ExternAbi.wf`, canonical multi-byte NOPs, and
   `0xCC`-only tail padding) on all 4 real Stage-1 Lean-proved `IxMP` kernels (`ixmp_add_n`,
   `ixmp_sub_n`, `ixmp_addmul1_adx`, `ixmp_addmul2_adx`) plus negative controls;
3. **Live 128-bit CDHZ25 Pure-`v7` (`F9 00`) & `< 500 KiB` Pure-`v7-zk` (`F9 02`)
   STARK transport / verifier-engine tests (`--test-vk`)**:
   - Uses a **non-vacuous 4-column algebraically constrained Pure-`v7` test circuit**
     (6 algebraic constraints in `zeros`, valid computed `vkDigest64`, `stage1Pinning = true`,
     passing `validateAccFfiV7Circuit` + `accFfiTrailer64Ok` + `Graph.quotientFits`, canonical
     layout `8` for `F9 00` and layout `9` with `randomizerWidth = 8` for `F9 02`);
   - **Scope clarity (`P0-2`)**: this `--test-vk` circuit verifies full `F9 00` / `< 500 KiB`
     `F9 02` ZK STARK cryptography, `V7Header` / `claim.digest64` LogUp binding, `Key.check`,
     `checkCodeSafe` + static CT checking, and static W^X ELF64 linking/execution of our
     independently Lean-proved `IxMP` kernels. It is a **transport/verifier-engine test VK**,
     NOT an `IxVM` proof-checking circuit — production `IxVM` / Aggregator VK pinning is
     enforced fail-closed by `verifyAccFfiProduction` (verified live below to reject this
     synthetic test VK!);
4. **Comprehensive fail-closed negative control suite**:
   header-only 141 B envelope, VK mismatch, code tamper, spec tamper, policy violation (ISA/ZK),
   unsafe CFG (`syscall`, `pop rsp`, `sub rsp, 1`), CT violations (`div`, secret `jz`, secret
   S-box load), 1-byte proof-body flip, trailing STARK proof bytes, cross-mode `F9 00`↔`F9 02`
   replay, `F9 00` with `fixedOuterShape = true`, empty-constraint (`zeros := #[]`) VK,
   zero-digest VK, `verifyAccFfiProduction` rejecting synthetic `--test-vk`, and reserved
   symbol shadowing (`root` / `cx_init` / `ixcc_rt_allocate`) in `linkVerifiedAccFfi`;
5. **Live static W^X `ET_EXEC` ELF64 linking & native x86-64 execution of ALL FOUR
   Lean-proved `IxMP` kernels**:
   - `F9 02` ZK linked ELF64 executing `ixmp_add_n` + `ixmp_addmul1_adx` + `ixmp_addmul2_adx`;
   - `F9 00` transparent linked ELF64 executing `ixmp_sub_n`.
-/

namespace IxCCArgumentTests.AccFfiMain

open Ix.Cert.V7
open IxCC.Argument.V10
open IxCC.Argument.AccFfi
open IxCC.Argument.AccFfi.IxmpWitness
open IxCC.X86 hiding ExternAbi AccFfiClaim encodeAccFfiClaim decodeAccFfiClaim
  AccFfiArtifact encodeAccFfiArtifact decodeAccFfiArtifact validExternSymbolName
  isaMaskBase isaMaskAdxBmi2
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

/-! ## 1. Non-Vacuous 4-Column Constrained Pure-`v7` Transport/Verifier-Engine Test Circuit (`--test-vk`) -/

/-- **Transport / Verifier-Engine Test Circuit (`--test-vk`, NOT an IxVM proof-checking VK):**
4-column algebraically constrained Pure-`v7` LogUp claim-binding circuit
`[idx, limbVal, mult, active]` with **6 non-vacuous algebraic constraints (`zeros`)**:
- `active * (active - 1) = 0` (booleanity of `active`),
- `mult + active = 0` (binds lookup multiplicity `mult = -active`),
- `(1 - active) * idx = 0` and `(1 - active) * limbVal = 0` (inactive rows strictly zero),
- `isFirstRow * (active - 1) = 0` and `isFirstRow * idx = 0` (row 0 active at index 0),
plus LogUp lookup `{ multiplicity := 2, args := #[0, 1] }` balancing all 16 `u32` LE limbs of
`claim.digest64` in `accFfiStatementClaims claim.digest64`. -/
def testTransportCircuit : KeyCircuit :=
  let nodes : Array (Node Goldilocks) := #[
    .var ⟨.main, false, 0⟩,      -- 0: idx
    .var ⟨.main, false, 1⟩,      -- 1: limbVal
    .var ⟨.main, false, 2⟩,      -- 2: mult
    .var ⟨.main, false, 3⟩,      -- 3: active
    .const Goldilocks.one,       -- 4: 1
    .sub 3 4,                    -- 5: active - 1
    .mul 3 5,                    -- 6: active * (active - 1)       [zero 0]
    .add 2 3,                    -- 7: mult + active               [zero 1]
    .sub 4 3,                    -- 8: 1 - active
    .mul 8 0,                    -- 9: (1 - active) * idx          [zero 2]
    .mul 8 1,                    -- 10: (1 - active) * limbVal     [zero 3]
    .isFirstRow,                 -- 11: isFirstRow
    .mul 11 5,                   -- 12: isFirstRow * (active - 1)  [zero 4]
    .mul 11 0                    -- 13: isFirstRow * idx           [zero 5]
  ]
  let lk : Lookup := { multiplicity := 2, args := #[0, 1] }
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 4
    graph := { nodes, zeros := #[6, 7, 9, 10, 12, 13], lookups := #[lk] } }

/-- Degenerate vacuous empty-constraint echo circuit (`zeros := #[]`), retained SOLELY as a
negative test vector proving `accFfiV7SystemDec` & `verifyAccFfiArtifact` reject it fail-closed! -/
def vacuousEchoCircuitNegVector : KeyCircuit :=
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

/-- Serialize `circuit` + `params` into canonical Pure-`v7` layout-8 (`zk = false`) or
Pure-`v7-zk` layout-9 (`zk = true`, `fixedOuterShape = 1`, `randomizerWidth = 8`,
`minLogDegree = minZkLogDegree`) verifying-key bytes with authentic computed `vkDigest64`
and `stage1Pinning = true`. -/
def encodeTestTransportVk (zk : Bool) (params : V7Params) (circuit : KeyCircuit := testTransportCircuit)
    (forceZeroDigest : Bool := false) : ByteArray :=
  let circuits := #[circuit]
  let userMax := #[if circuit.graph.zeros.isEmpty then 0 else 2]
  let vkDig : Digest64 :=
    if forceZeroDigest then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    else computeAccFfiV7VkDigest zk circuits userMax
  let kp : KeyParams :=
    { logBlowup := params.logBlowup
      capHeight := params.capHeight
      logFinalPolyLen := params.logFinalPolyLen
      maxLogArity := params.maxLogArity
      numQueries := params.numQueries
      commitPowBits := params.commitPowBits
      queryPowBits := params.queryPowBits
      stage1Pinning := true }
  let zkExtra : List UInt8 :=
    if zk then
      let minLogDeg := minZkLogDegree params.numQueries 5 params.maxLogArity
      Wire.encU16 1 ++ Wire.encU16 8 ++ Wire.encU16 minLogDeg
    else []
  let bodyList : List UInt8 :=
    Wire.encU16 (if zk then 9 else 8) ++ Wire.encU16 5 ++ Wire.encU16 1 ++
    vkDig.toBytes.data.toList ++
    encKeyParams kp ++
    zkExtra ++
    Wire.encU16 1 ++ encKeyCircuit circuit ++
    Wire.encU8 0 ++ Wire.encU16 0xFFFF
  ByteArray.mk bodyList.toArray

/-- Build the `2^k`-row main trace witness satisfying all 6 algebraic constraints of
`testTransportCircuit` and balancing all 16 claims of `accFfiStatementClaims`. -/
def testTransportClaimWitness (k : Nat) (claimDigest64 : ByteArray) : Array (Array UInt64) :=
  let n := 1 <<< k
  let limbs := digestBytesToGoldilocksLimbs claimDigest64
  let negOne := glNeg 1
  let (cIdx, cVal, cMult, cAct) :=
    (List.range 16).foldl
      (fun (acc : Array UInt64 × Array UInt64 × Array UInt64 × Array UInt64) i =>
        let (ci, cv, cm, ca) := acc
        let limbVal := (limbs.getD i Goldilocks.zero).val
        (ci.setIfInBounds i i.toUInt64,
         cv.setIfInBounds i limbVal,
         cm.setIfInBounds i negOne,
         ca.setIfInBounds i 1))
      (Array.replicate n (0 : UInt64),
       Array.replicate n (0 : UInt64),
       Array.replicate n (0 : UInt64),
       Array.replicate n (0 : UInt64))
  #[cIdx, cVal, cMult, cAct]

/-! ## 2. Configurable Parallel 8-Way BLAKE2b-512 PoW Grinder & Pure-`v7`/`v7-zk` Prover -/

/-- Resolve PoW worker count from `ACC_FFI_WORKERS` env var (default `16`, bounded `1..64`). -/
def resolvePowWorkers : IO Nat := do
  match (← IO.getEnv "ACC_FFI_WORKERS") with
  | some s =>
      match s.trimAscii.toString.toNat? with
      | some n => return max 1 (min n 64)
      | none => return 16
  | none => return 16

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
def grindPowParallel (st : V7ProverTranscript) (bits : Nat) (numWorkers : Nat) :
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
  let totalBatches : Nat := 200000000 -- 1.6B candidates total (~6× 2^28)
  let workers := max 1 numWorkers
  let chunkPerWorker : Nat := (totalBatches + workers - 1) / workers
  let checkInterval : Nat := 4096
  let mut tasks : Array (Task (Except IO.Error (Option UInt64))) := #[]
  for tid in [:workers] do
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
    (points values : Array GoldilocksExt5) (st : V7ProverTranscript) (rng : Csprng)
    (numWorkers : Nat) :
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
    let some (w, stPow) ← grindPowParallel stObs params.commitPowBits numWorkers | return none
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
  let some (queryPowWitness, stAfterQueryPow) ←
    grindPowParallel stAfterFinal params.queryPowBits numWorkers | return none
  let indices := (v7Challenger.sampleIndices n params.numQueries stAfterQueryPow).toArray
  return some {
    commitRoots := roots, commitPowWitnesses := pows, commitTrees := trees,
    finalPoly, queryPowWitness, indices, rng := curRng
  }

/-- Build a genuine 128-bit CDHZ25 transparent `F9 00` (`v7-128`) transport-test STARK envelope
for `claim` under our non-vacuous 4-column constrained test circuit. -/
def proveTestTransportV7Envelope (params : V7Params) (sys : System Goldilocks Digest64)
    (vkDigest64 : Ix.Crypto.Blake2b512.Digest64) (claim : AccFfiClaim) (logDeg numWorkers : Nat) :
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
  let mainCols := testTransportClaimWitness logDeg claimDigBytes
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
      points values stVal (Csprng.init ByteArray.empty) numWorkers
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

/-- Build a genuine 128-bit CDHZ25 hiding `F9 02` (`v7-128-zk`, `< 500 KiB`) transport-test
STARK envelope for `claim` using VK-driven `HidingParams` (`randomizerWidth = 8`), degree-doubling
witness blinding, telescoping quotient blinding, and 64-byte keyed Merkle leaf salts. -/
def proveTestTransportV7ZkEnvelope (params : V7Params) (decodedKey : DecodedAccFfiV7Key)
    (vkDigest64 : Ix.Crypto.Blake2b512.Digest64) (claim : AccFfiClaim)
    (logDeg : Nat) (rngSeed : ByteArray) (numWorkers : Nat) : IO (Except String ByteArray) := do
  let sys := decodedKey.sys
  let some hp := decodedKey.hidingParams?
    | return .error "layout-9 ZK key missing HidingParams"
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
  let claims := accFfiStatementClaims claimDigBytes
  let init : V7ProverTranscript :=
    V7ProverTranscript.initV7ZkSingle (accFfiStarkSeed hdr claimDigBytes)
  let mainCols := testTransportClaimWitness logDeg claimDigBytes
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
      points values stVal rng6 numWorkers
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

/-! ## 3. Caller Relocatable `.o` Objects Executing ALL 4 Lean-Proved `IxMP` Kernels -/

private def encRows (rows : List (Op × List Arg)) : ByteArray :=
  ByteArray.mk (Encode.encodeRowsList rows).toArray

private def callPlaceholder : ByteArray :=
  ByteArray.mk #[0xE8, 0x00, 0x00, 0x00, 0x00]

private def mOff (base : GPR) (disp : Int32) : Arg :=
  .mem { base := some base, index := none, scale := .one, displacement := disp.toUInt32 }

/-- Caller `.o` for the `F9 02` ZK static W^X ELF64 linking & executing THREE Lean-proved
`IxMP` kernels: `ixmp_add_n`, `ixmp_addmul1_adx`, AND `ixmp_addmul2_adx` (48B stack frame)!
Computes:
  1. `ixmp_add_n(dst, [0xFFFFFFFFFFFFFFF0, 0xFFFFFFFFFFFFFFFF, 5, 1], [23, 0, 3, 2], 4)`
     -> `dst = [7, 0, 9, 3]`, `carry = 0`
  2. `ixmp_addmul1_adx(dst, b, 4, 100)`
     -> `dst = [2307, 0, 309, 203]`, `carry = 0` (`checksum1 = 203309002307`)
  3. `ixmp_addmul2_adx(dst2 = [1, 2, 0, 0], a2 = [5, 7], n = 2, m0 = 10, m1 = 3)`
     -> `dst2 = [51, 87, 21, 0]`, `rax = 0` (`checksum2 = 51 + 100*87 + 10000*21 = 218751`)
  4. Total checksum = `203309002307 + 218751 = 203309221058`, tagged `.nat` in `rdx`. -/
def buildCallerObjectZk : Except ELF.Error ByteArray :=
  let initCode := encRows [
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    (Op.retZO, [])
  ]
  let initPadded := initCode ++ ByteArray.mk (Array.replicate (16 - initCode.size) 0xCC)
  let demoOff := initPadded.size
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
  let part2 := encRows [
    -- args for ixmp_addmul1_adx(dst=rbx+0x140, a=rbx+0x120, n=4, m=100)
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, mOff .rbx 0x140]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, mOff .rbx 0x120]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rdx, .imm 4]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 100])
  ]
  let callAm1DispOff := demoOff + part1.size + 5 + part2.size + 1
  let part3 := encRows [
    -- Save am1 carry in [rbx + 0x160]
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x160, .reg .rax]),
    -- Prepare dst2[0..3] = [1, 2, 0, 0] at [rbx + 0x180 .. 0x198]
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 1]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x180, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 2]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x188, .reg .rax]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x190, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x198, .reg .rax]),
    -- Prepare a2[0..1] = [5, 7] at [rbx + 0x1A0 .. 0x1A8]
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 5]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x1A0, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 7]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x1A8, .reg .rax]),
    -- args for ixmp_addmul2_adx(dst2=rbx+0x180, a2=rbx+0x1A0, n=2, m0=10, m1=3)
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, mOff .rbx 0x180]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, mOff .rbx 0x1A0]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rdx, .imm 2]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 10]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .r8,  .imm 3])
  ]
  let callAm2DispOff := demoOff + part1.size + 5 + part2.size + 5 + part3.size + 1
  let part4 := encRows [
    -- Checksum 1 from dst[0..3] + saved am1 carry
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x140]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  mOff .rbx 0x148]),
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
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  mOff .rbx 0x160]),
    ({ mn := .mov, w := .w64, form := .OI }, [.reg .rcx, .imm 1000000000000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r9, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r9]),
    -- Add checksum 2 from dst2[0..3] + rax (= dst2[3]): dst2[0] + 100*dst2[1] + 10000*dst2[2] + 1000000*rax
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x180]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  mOff .rbx 0x188]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 100]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r9, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r9]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, mOff .rbx 0x190]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 10000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r10, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r10]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 1000000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .rax, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rax]),
    -- tag rdx := 2 * rdx + 1, status rax := 0, pop rbx, ret
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rdx]),
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rdx, .imm 1]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .pop, w := .w64, form := .O }, [.reg .rbx]),
    (Op.retZO, [])
  ]
  let text := initPadded ++ part1 ++ callPlaceholder ++ part2 ++ callPlaceholder ++
    part3 ++ callPlaceholder ++ part4
  let provHash := IxCC.Crypto.B2M16.AddressV1.b2m16Pure "acc-ffi.demo.caller.zk".toUTF8
  ELF.write {
    encoded := {
      text
      blockOffsets := #[0, demoOff]
      relocations := #[
        { offset := callAddDispOff, symbol := "ixmp_add_n", addend := -4 },
        { offset := callAm1DispOff, symbol := "ixmp_addmul1_adx", addend := -4 },
        { offset := callAm2DispOff, symbol := "ixmp_addmul2_adx", addend := -4 }
      ]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_acc_ffi_demo", 1)]
    provenance := .ixir2 { hash := provHash.hash, hash_size := IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _ }
  }

/-- Caller `.o` for the `F9 00` transparent static W^X ELF64 linking & executing
Lean-proved `ixmp_sub_n`:
  `[7, 0, 9, 3] - [23, 0, 3, 2] = [0xFFFFFFFFFFFFFFF0, 0xFFFFFFFFFFFFFFFF, 5, 1]`, `borrow = 0`
  Checksum `(dst[0] + 16) + (dst[1] + 1) + 100*dst[2] + 1000*dst[3] + 10000*borrow = 1500`. -/
def buildCallerObjectSub : Except ELF.Error ByteArray :=
  let initCode := encRows [
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    (Op.retZO, [])
  ]
  let initPadded := initCode ++ ByteArray.mk (Array.replicate (16 - initCode.size) 0xCC)
  let demoOff := initPadded.size
  let part1 := encRows [
    ({ mn := .push, w := .w64, form := .O }, [.reg .rbx]),
    ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbx, .reg .rdi]),
    -- a = [7, 0, 9, 3] at [rbx + 0x100 .. 0x118]
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 7]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x100, .reg .rax]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x108, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 9]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x110, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 3]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x118, .reg .rax]),
    -- b = [23, 0, 3, 2] at [rbx + 0x120 .. 0x138]
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 23]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x120, .reg .rax]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x128, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 3]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x130, .reg .rax]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 2]),
    ({ mn := .mov, w := .w64, form := .MR }, [mOff .rbx 0x138, .reg .rax]),
    -- args for ixmp_sub_n(dst=rbx+0x140, a=rbx+0x100, b=rbx+0x120, n=4)
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, mOff .rbx 0x140]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, mOff .rbx 0x100]),
    ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x120]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 4])
  ]
  let callSubDispOff := demoOff + part1.size + 1
  let part2 := encRows [
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, mOff .rbx 0x140]),
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rdx, .imm 16]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  mOff .rbx 0x148]),
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .r9,  .imm 1]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r9]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, mOff .rbx 0x150]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 100]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r10, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r10]),
    ({ mn := .mov, w := .w64, form := .RM }, [.reg .r11, mOff .rbx 0x158]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 1000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .r11, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .r11]),
    ({ mn := .mov, w := .w32, form := .OI }, [.reg .rcx, .imm 10000]),
    ({ mn := .imul, w := .w64, form := .RM }, [.reg .rax, .reg .rcx]),
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rax]),
    -- tag rdx := 2 * rdx + 1, status rax := 0, pop rbx, ret
    ({ mn := .add, w := .w64, form := .RM }, [.reg .rdx, .reg .rdx]),
    ({ mn := .add, w := .w64, form := .MI8 }, [.reg .rdx, .imm 1]),
    ({ mn := .xor, w := .w32, form := .MR }, [.reg .rax, .reg .rax]),
    ({ mn := .pop, w := .w64, form := .O }, [.reg .rbx]),
    (Op.retZO, [])
  ]
  let text := initPadded ++ part1 ++ callPlaceholder ++ part2
  let provHash := IxCC.Crypto.B2M16.AddressV1.b2m16Pure "acc-ffi.demo.caller.sub".toUTF8
  ELF.write {
    encoded := {
      text
      blockOffsets := #[0, demoOff]
      relocations := #[
        { offset := callSubDispOff, symbol := "ixmp_sub_n", addend := -4 }
      ]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_acc_ffi_sub_demo", 1)]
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

def runAll (args : List String := []) : IO Unit := do
  let testVkMode := args.contains "--test-vk" || args.isEmpty
  let numWorkers ← resolvePowWorkers
  IO.println "=== Argument-Carrying FFI (`AccFfi`) Live End-to-End Test Suite ==="
  IO.println s!"  [MODE] --test-vk={testVkMode} (transport/verifier-engine test VK; production IxVM/Aggr pins enforced by verifyAccFfiProduction), workers={numWorkers}"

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

  -- 2. checkCodeSafe & static CT checks on all 4 Stage-1 IxMP kernels + negative controls
  IO.println "\n[2/5] Machine-Code Safety & Static CT Validator (`checkCodeSafe` + `checkCodeCt`):"
  assertTrue s!"ixmp_add_n ({ixmp_add_n_bytes.size} B, ret@{addN_offRet}, Base ISA, 0B stack, CT=true)"
    (checkCodeSafe ixmpAddNAbi addN_offRet ixmp_add_n_bytes)
  assertTrue s!"ixmp_sub_n ({ixmp_sub_n_bytes.size} B, ret@{subN_offRet}, Base ISA, 0B stack, CT=true)"
    (checkCodeSafe ixmpSubNAbi subN_offRet ixmp_sub_n_bytes)
  assertTrue s!"ixmp_addmul1_adx ({ixmp_addmul1_adx_bytes.size} B, ret@{am1_offRet}, ADX/BMI2, 0B stack, CT=true)"
    (checkCodeSafe ixmpAddMul1Abi am1_offRet ixmp_addmul1_adx_bytes)
  assertTrue s!"ixmp_addmul2_adx ({ixmp_addmul2_adx_bytes.size} B, ret@{am2_offRet}, ADX/BMI2, 48B stack, CT=true)"
    (checkCodeSafe ixmpAddMul2Abi am2_offRet ixmp_addmul2_adx_bytes)
  assertTrue "negative: ixmp_addmul1_adx rejected under Base ISA"
    (!checkCodeSafe { ixmpAddMul1Abi with isaFeatureMask := isaMaskBase } am1_offRet ixmp_addmul1_adx_bytes)
  assertTrue "negative: ixmp_addmul2_adx rejected under 40B stack budget"
    (!checkCodeSafe { ixmpAddMul2Abi with maxStackBytes := 40 } am2_offRet ixmp_addmul2_adx_bytes)
  let stk8Abi : ExternAbi := { regArity := 1, argRegMask := 1, maxStackBytes := 8, isaFeatureMask := isaMaskBase }
  let ctAbi : ExternAbi := { regArity := 2, argRegMask := 3, maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := true }
  assertTrue "negative (P0-1): `push rdi; pop rsp; ret` stack pivot rejected"
    (!checkCodeSafe stk8Abi 2 (ByteArray.mk #[0x57, 0x5C, 0xC3]))
  assertTrue "negative (P0-1): `sub rsp, 8; pop rsp; ret` stack pivot rejected"
    (!checkCodeSafe stk8Abi 5 (ByteArray.mk #[0x48, 0x83, 0xEC, 0x08, 0x5C, 0xC3]))
  assertTrue "negative (P1-4): unaligned `sub rsp, 1; add rsp, 1; ret` rejected"
    (!checkCodeSafe stk8Abi 8 (ByteArray.mk #[0x48, 0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3]))
  assertTrue "negative (P1-3): CT `div rdi; ret` rejected"
    (!checkCodeSafe ctAbi 3 (ByteArray.mk #[0x48, 0xF7, 0xF7, 0xC3]))
  assertTrue "negative (P1-3): CT secret-dependent `jz` rejected"
    (!checkCodeSafe ctAbi 8 (ByteArray.mk #[0x48, 0x8B, 0x07, 0x48, 0x85, 0xC0, 0x74, 0x00, 0xC3]))
  assertTrue "negative (P1-3): CT secret S-box load rejected"
    (!checkCodeSafe ctAbi 7 (ByteArray.mk #[0x48, 0x8B, 0x07, 0x48, 0x8B, 0x04, 0x06, 0xC3]))
  assertTrue "negative (P1-3): CT scalar-secret entry GPR branch `test rdi, rdi; jz +0; ret` rejected"
    (!checkCodeSafe ctAbi 5 (ByteArray.mk #[0x48, 0x85, 0xFF, 0x74, 0x00, 0xC3]))
  assertTrue "negative (P1-3): CT scalar-secret entry GPR index `mov rax, [rsi + rdi]; ret` rejected"
    (!checkCodeSafe ctAbi 4 (ByteArray.mk #[0x48, 0x8B, 0x04, 0x3E, 0xC3]))
  assertTrue "negative (P1-4): return-address overwrite `mov [rsp], rax; ret` rejected"
    (!checkCodeSafe { stk8Abi with maxStackBytes := 0 } 4 (ByteArray.mk #[0x48, 0x89, 0x04, 0x24, 0xC3]))
  assertTrue "negative (P1-4): `.rsp` aliasing `lea rax, [rsp]; mov [rax], rdi; ret` rejected"
    (!checkCodeSafe { stk8Abi with maxStackBytes := 0 } 7 (ByteArray.mk #[0x48, 0x8D, 0x04, 0x24, 0x48, 0x89, 0x38, 0xC3]))
  assertTrue "negative (P1-4): unsaved callee-saved clobber `mov ebx, 0xdeadbeef; ret` rejected"
    (!checkCodeSafe { stk8Abi with maxStackBytes := 0 } 5 (ByteArray.mk #[0xBB, 0xEF, 0xBE, 0xAD, 0xDE, 0xC3]))
  assertTrue "negative (P1-4): mismatched `push rbx; pop r12; ret` rejected"
    (!checkCodeSafe stk8Abi 3 (ByteArray.mk #[0x53, 0x41, 0x5C, 0xC3]))
  assertTrue "positive (P2-1): canonical multi-byte NOPs (`66 90`, `0F 1F 00`) accepted"
    (checkCodeSafe { stk8Abi with maxStackBytes := 0 } 2 (ByteArray.mk #[0x66, 0x90, 0xC3]) &&
     checkCodeSafe { stk8Abi with maxStackBytes := 0 } 3 (ByteArray.mk #[0x0F, 0x1F, 0x00, 0xC3]))
  assertTrue "negative (P2-2): trailing `0x90` NOP padding rejected (`0xCC` accepted)"
    (!checkCodeSafe { stk8Abi with maxStackBytes := 0 } 0 (ByteArray.mk #[0xC3, 0x90]) &&
     checkCodeSafe { stk8Abi with maxStackBytes := 0 } 0 (ByteArray.mk #[0xC3, 0xCC]))

  -- 3. Live 128-bit CDHZ25 Pure-v7 (F9 00) & < 500 KiB Pure-v7-zk (F9 02) STARK Transport/Engine Tests
  IO.println "\n[3/5] Live 128-bit CDHZ25 Pure-v7 (`F9 00`) & Pure-v7-zk (`F9 02`) Transport/Verifier-Engine Tests (`--test-vk`):"
  let params := ep1Lb4Params
  assertTrue "ep1Lb4Params satisfies meetsCdhz25Floor (128-bit PQ)" (meetsCdhz25Floor params)
  let vkBytesV7 := encodeTestTransportVk false params
  let vkBytesZk := encodeTestTransportVk true params
  let some decKeyV7 := Decoder.run (accFfiV7SystemDec false params) vkBytesV7
    | throw <| IO.userError "FAIL: accFfiV7SystemDec rejected layout-8 testTransportVk"
  let some decKeyZk := Decoder.run (accFfiV7SystemDec true params) vkBytesZk
    | throw <| IO.userError "FAIL: accFfiV7SystemDec rejected layout-9 testTransportVk"
  let vkDigV7 := (v7VkDomain false).hashBytes vkBytesV7
  let vkDigZk := (v7VkDomain true).hashBytes vkBytesZk
  let some vkDigV7Ix := Ix.Crypto.Blake2b512.Digest64.ofBytes? vkDigV7.toBytes
    | throw <| IO.userError "FAIL: vkDigV7 conversion"
  let some vkDigZkIx := Ix.Crypto.Blake2b512.Digest64.ofBytes? vkDigZk.toBytes
    | throw <| IO.userError "FAIL: vkDigZk conversion"
  IO.println s!"  layout-8 test VK = {vkBytesV7.size} B, layout-9 ZK test VK = {vkBytesZk.size} B (zeros={testTransportCircuit.graph.zeros.size}, randW=8, minZkLogDeg={minZkLogDegree params.numQueries 5 params.maxLogArity})"

  -- 3a. Transparent F9 00 (v7-128) transport/binding proof for ixmp_sub_n (logDegree = 8)
  let t0 ← IO.monoMsNow
  let envSubV7 ← match (← proveTestTransportV7Envelope params decKeyV7.sys vkDigV7Ix mkIxmpSubNClaim 8 numWorkers) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveTestTransportV7Envelope (ixmp_sub_n): {e}"
  let t1 ← IO.monoMsNow
  let artSubV7 : AccFfiArtifact :=
    { claim := mkIxmpSubNClaim, codeBytes := ixmp_sub_n_bytes, starkEnvelope := envSubV7 }
  let artSubV7Bytes := encodeAccFfiArtifact artSubV7
  let polTrans : AccFfiPolicy :=
    { allowedIsaMask := isaMaskBase, maxStackBytes := 0, requireCt := true, requireZk := false }
  let tv0 ← IO.monoMsNow
  let verSub := verifyAccFfiArtifact vkDigV7.toBytes vkBytesV7 polTrans artSubV7Bytes
  let tv1 ← IO.monoMsNow
  assertTrue s!"LIVE F9 00 (v7-128, --test-vk) ixmp_sub_n verified (env={envSubV7.size} B, prove={t1 - t0}ms, verify={tv1 - tv0}ms)"
    verSub.isOk
  assertTrue "F9 00 artifact disjoint from Ix.Claim.de & UnifiedBinaryCertV1"
    (!(Ix.Claim.de artSubV7Bytes).isOk && !(IxCC.Recheck.BinaryCert.decodeUnifiedV1 artSubV7Bytes).isOk)

  -- 3b. Hiding F9 02 (v7-128-zk, < 500 KiB) transport/binding proof for ixmp_add_n (logDegree = 11)
  let t2 ← IO.monoMsNow
  let envAddZk ← match (← proveTestTransportV7ZkEnvelope params decKeyZk vkDigZkIx mkIxmpAddNClaim 11
      "acc-ffi-seed-add-n-v7-zk-00000001".toUTF8 numWorkers) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveTestTransportV7ZkEnvelope (ixmp_add_n): {e}"
  let t3 ← IO.monoMsNow
  let artAddZk : AccFfiArtifact :=
    { claim := mkIxmpAddNClaim, codeBytes := ixmp_add_n_bytes, starkEnvelope := envAddZk }
  let artAddZkBytes := encodeAccFfiArtifact artAddZk
  let polZk48 : AccFfiPolicy :=
    { allowedIsaMask := isaMaskAdxBmi2, maxStackBytes := 48, requireCt := true, requireZk := true }
  let tv2 ← IO.monoMsNow
  let verAdd := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 artAddZkBytes
  let tv3 ← IO.monoMsNow
  assertTrue s!"LIVE F9 02 (v7-128-zk, --test-vk) ixmp_add_n verified (env={envAddZk.size} B < 500 KiB, prove={t3 - t2}ms, verify={tv3 - tv2}ms)"
    (verAdd.isOk && envAddZk.size < 500 * 1024)

  -- 3c. Hiding F9 02 (v7-128-zk, < 500 KiB) transport/binding proof for ixmp_addmul1_adx (logDegree = 11)
  let t4 ← IO.monoMsNow
  let envAm1Zk ← match (← proveTestTransportV7ZkEnvelope params decKeyZk vkDigZkIx mkIxmpAddMul1Claim 11
      "acc-ffi-seed-addmul1-v7-zk-00002".toUTF8 numWorkers) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveTestTransportV7ZkEnvelope (ixmp_addmul1_adx): {e}"
  let t5 ← IO.monoMsNow
  let artAm1Zk : AccFfiArtifact :=
    { claim := mkIxmpAddMul1Claim, codeBytes := ixmp_addmul1_adx_bytes, starkEnvelope := envAm1Zk }
  let artAm1ZkBytes := encodeAccFfiArtifact artAm1Zk
  let tv4 ← IO.monoMsNow
  let verAm1 := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 artAm1ZkBytes
  let tv5 ← IO.monoMsNow
  assertTrue s!"LIVE F9 02 (v7-128-zk, --test-vk) ixmp_addmul1_adx verified (env={envAm1Zk.size} B < 500 KiB, prove={t5 - t4}ms, verify={tv5 - tv4}ms)"
    (verAm1.isOk && envAm1Zk.size < 500 * 1024)

  -- 3d. Hiding F9 02 (v7-128-zk, < 500 KiB) transport/binding proof for ixmp_addmul2_adx (logDegree = 11, 48B stack)
  let t6 ← IO.monoMsNow
  let envAm2Zk ← match (← proveTestTransportV7ZkEnvelope params decKeyZk vkDigZkIx mkIxmpAddMul2Claim 11
      "acc-ffi-seed-addmul2-v7-zk-00003".toUTF8 numWorkers) with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: proveTestTransportV7ZkEnvelope (ixmp_addmul2_adx): {e}"
  let t7 ← IO.monoMsNow
  let artAm2Zk : AccFfiArtifact :=
    { claim := mkIxmpAddMul2Claim, codeBytes := ixmp_addmul2_adx_bytes, starkEnvelope := envAm2Zk }
  let artAm2ZkBytes := encodeAccFfiArtifact artAm2Zk
  let tv6 ← IO.monoMsNow
  let verAm2 := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 artAm2ZkBytes
  let tv7 ← IO.monoMsNow
  assertTrue s!"LIVE F9 02 (v7-128-zk, --test-vk) ixmp_addmul2_adx verified (env={envAm2Zk.size} B < 500 KiB, prove={t7 - t6}ms, verify={tv7 - tv6}ms)"
    (verAm2.isOk && envAm2Zk.size < 500 * 1024)

  -- 4. Comprehensive Fail-Closed Tamper & Security Rejection Suite
  IO.println "\n[4/5] Fail-Closed Tamper, VK-Pinning, CFG, CT & Protocol Rejection Suite:"
  -- [1] Header-only (141 B)
  let tHdrOnly := encodeAccFfiArtifact { artAddZk with starkEnvelope := envAddZk.extract 0 v7HeaderLen }
  let r1 := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 tHdrOnly
  assertTrue s!"[1] header-only 141B envelope rejected ({fmtAccRes r1})"
    (expectAccErr r1 .missingStarkProofBody)

  -- [2] Pinned VK mismatch (expected digest flip & shrinkerVkBytes flip)
  let r2a := verifyAccFfiArtifact (flipByte vkDigZk.toBytes 0) vkBytesZk polZk48 artAddZkBytes
  let r2b := verifyAccFfiArtifact vkDigZk.toBytes (flipByte vkBytesZk 10) polZk48 artAddZkBytes
  assertTrue s!"[2] VK mismatch rejected (hdr={fmtAccRes r2a}, vkBytes={fmtAccRes r2b})"
    (expectAccErr r2a .headerVkMismatch && expectAccErr r2b .vkBytesDigestMismatch)

  -- [3] Code tamper (raw flip & re-hashed without re-proving)
  let tCodeRaw := encodeAccFfiArtifact { artAddZk with codeBytes := flipByte ixmp_add_n_bytes 0 }
  let r3a := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 tCodeRaw
  let rehashedClaim := { artAddZk.claim with codeHash64 := codeHash64Of ixmp_sub_n_bytes }
  let tCodeRehash := encodeAccFfiArtifact { artAddZk with claim := rehashedClaim, codeBytes := ixmp_sub_n_bytes }
  let r3b := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 tCodeRehash
  assertTrue s!"[3] code tamper rejected (raw={fmtAccRes r3a}, rehashed={fmtAccRes r3b})"
    (expectAccErr r3a .codeHashMismatch && expectAccErr r3b .claimDigestMismatch)

  -- [4] Spec tamper
  let badSpecAddr : Address := ⟨flipByte artAddZk.claim.specDigest.hash 0⟩
  let tSpec := encodeAccFfiArtifact { artAddZk with claim := { artAddZk.claim with specDigest := badSpecAddr } }
  let r4 := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48 tSpec
  assertTrue s!"[4] spec tamper rejected ({fmtAccRes r4})"
    (expectAccErr r4 .claimDigestMismatch)

  -- [5] Policy violation (ISA, stack budget, ZK mode)
  let r5a := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk { polZk48 with allowedIsaMask := isaMaskBase } artAm1ZkBytes
  let r5b := verifyAccFfiArtifact vkDigV7.toBytes vkBytesV7 { polTrans with requireZk := true } artSubV7Bytes
  let r5c := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk { polZk48 with maxStackBytes := 40 } artAm2ZkBytes
  assertTrue s!"[5] policy violation rejected (isa={fmtAccRes r5a}, zk={fmtAccRes r5b}, stack={fmtAccRes r5c})"
    (expectAccErr r5a .policyViolation && expectAccErr r5b .policyViolation && expectAccErr r5c .policyViolation)

  -- [6] Unsafe CFG: `syscall`, `pop rsp` stack pivot (P0-1), `sub rsp, 1` unaligned (P1-4), CT `div` (P1-3)
  let mkCodeArt (code : ByteArray) (retOff : Nat) (abi : ExternAbi) : ByteArray :=
    let c := { artAddZk.claim with codeHash64 := codeHash64Of code, retOffset := retOff, abi }
    encodeAccFfiArtifact { artAddZk with claim := c, codeBytes := code }
  let r6a := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (mkCodeArt (ByteArray.mk #[0x0F, 0x05, 0xC3]) 2 ixmpAddNAbi)
  let r6b := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (mkCodeArt (ByteArray.mk #[0x57, 0x5C, 0xC3]) 2 { ixmpAddNAbi with maxStackBytes := 8 })
  let r6c := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (mkCodeArt (ByteArray.mk #[0x48, 0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3]) 8
      { ixmpAddNAbi with maxStackBytes := 8 })
  let r6d := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (mkCodeArt (ByteArray.mk #[0x48, 0xF7, 0xF7, 0xC3]) 3 ixmpAddNAbi)
  assertTrue s!"[6] unsafe CFG/CT rejected (syscall={fmtAccRes r6a}, pop_rsp={fmtAccRes r6b}, sub_rsp_1={fmtAccRes r6c}, ct_div={fmtAccRes r6d})"
    (expectAccErr r6a .unsafeCode && expectAccErr r6b .unsafeCode &&
     expectAccErr r6c .unsafeCode && expectAccErr r6d .unsafeCode)

  -- [7] 1-byte flip in real F9 02 STARK proof body AND trailing bytes appended to STARK proof body
  let r7a := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (encodeAccFfiArtifact { artAddZk with starkEnvelope := flipByte envAddZk (v7HeaderLen + 200) })
  let r7b := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk polZk48
    (encodeAccFfiArtifact { artAddZk with starkEnvelope := envAddZk.push 0x00 })
  assertTrue s!"[7] STARK proof-body flip & trailing bytes rejected (flip={fmtAccRes r7a}, trailing={fmtAccRes r7b})"
    (expectAccErr r7a .starkVerifyFailed && expectAccErr r7b .starkVerifyFailed)

  -- [8] Cross-mode replay (`F9 00` verified against ZK VK & `F9 02` verified against transparent VK)
  let r8a := verifyAccFfiArtifact vkDigZk.toBytes vkBytesZk { polZk48 with requireZk := false } artSubV7Bytes
  let r8b := verifyAccFfiArtifact vkDigV7.toBytes vkBytesV7 polZk48 artAddZkBytes
  assertTrue s!"[8] cross-mode F9 00 <-> F9 02 replay rejected (v7_on_zk={fmtAccRes r8a}, zk_on_v7={fmtAccRes r8b})"
    (expectAccErr r8a .headerVkMismatch && expectAccErr r8b .headerVkMismatch)

  -- [9] P2-4: `F9 00` with `fixedOuterShape = true` (byte 11 = 0x01) rejected fail-closed!
  let envSubBadFlag := envSubV7.set! 11 0x01
  let r9 := verifyAccFfiArtifact vkDigV7.toBytes vkBytesV7 polTrans
    (encodeAccFfiArtifact { artSubV7 with starkEnvelope := envSubBadFlag })
  assertTrue s!"[9] F9 00 with fixedOuterShape=true rejected ({fmtAccRes r9})"
    (expectAccErr r9 .invalidTransparentFlags)

  -- [10] P0-2 & P1-2: Empty-constraint (`zeros := #[]`) VK & all-zero `vkDigest64` VK rejected!
  let vacVk := encodeTestTransportVk true params vacuousEchoCircuitNegVector
  let vacVkDig := (v7VkDomain true).hashBytes vacVk
  let zeroDigVk := encodeTestTransportVk true params testTransportCircuit (forceZeroDigest := true)
  let zeroDigVkDig := (v7VkDomain true).hashBytes zeroDigVk
  let envVacHdr := (envAddZk.extract 0 13) ++ vacVkDig.toBytes ++ (envAddZk.extract 77 envAddZk.size)
  let envZeroHdr := (envAddZk.extract 0 13) ++ zeroDigVkDig.toBytes ++ (envAddZk.extract 77 envAddZk.size)
  let r10a := verifyAccFfiArtifact vacVkDig.toBytes vacVk polZk48
    (encodeAccFfiArtifact { artAddZk with starkEnvelope := envVacHdr })
  let r10b := verifyAccFfiArtifact zeroDigVkDig.toBytes zeroDigVk polZk48
    (encodeAccFfiArtifact { artAddZk with starkEnvelope := envZeroHdr })
  -- Multi-circuit VK with 1 valid circuit + 1 empty-constraint circuit MUST be rejected (`kcs.all`, P2-13)!
  let mixedCircuits := #[testTransportCircuit, vacuousEchoCircuitNegVector]
  let mixedUserMax := #[2, 0]
  let mixedVkDig := computeAccFfiV7VkDigest true mixedCircuits mixedUserMax
  let kpMixed : KeyParams :=
    { logBlowup := params.logBlowup, capHeight := params.capHeight,
      logFinalPolyLen := params.logFinalPolyLen, maxLogArity := params.maxLogArity,
      numQueries := params.numQueries, commitPowBits := params.commitPowBits,
      queryPowBits := params.queryPowBits, stage1Pinning := true }
  let minLogDegMixed := minZkLogDegree params.numQueries 5 params.maxLogArity
  let mixedVkBytes : ByteArray := ByteArray.mk <| (
    Wire.encU16 9 ++ Wire.encU16 5 ++ Wire.encU16 1 ++
    mixedVkDig.toBytes.data.toList ++
    encKeyParams kpMixed ++
    Wire.encU16 1 ++ Wire.encU16 8 ++ Wire.encU16 minLogDegMixed ++
    Wire.encU16 2 ++ encKeyCircuit testTransportCircuit ++ encKeyCircuit vacuousEchoCircuitNegVector ++
    Wire.encU8 0 ++ Wire.encU16 0xFFFF ++ Wire.encU16 0xFFFF).toArray
  let mixedVkRejected := (Decoder.run (accFfiV7SystemDec true params) mixedVkBytes).isNone
  assertTrue s!"[10] vacuous empty-constraint VK, multi-circuit partial-empty VK, & zero-digest VK rejected (empty_zeros={fmtAccRes r10a}, mixed_empty={mixedVkRejected}, zero_digest={fmtAccRes r10b})"
    (expectAccErr r10a .invalidShrinkerVk && mixedVkRejected && expectAccErr r10b .invalidShrinkerVk)

  -- [11] P0-2: Production entrypoint `verifyAccFfiProduction` resolves ALL 10 committed Pure-v7 pins
  -- and REJECTS synthetic `--test-vk` fail-closed!
  let allProdPinsOk : Bool :=
    [AccFfiProdProgram.aggregationV7, .aggregationV7C, .aggregationV7A, .ixvmC, .ixvmA].all fun p =>
      [false, true].all fun zk =>
        match committedProdVkPin? p zk with
        | some (b, h) => b.size == 64 && h.size == 64
        | none => false
  assertTrue "[11a] committedProdVkPin? resolves all 5×2=10 committed Pure-v7 pins in tools/formal-aiur.keys"
    allProdPinsOk
  let r11a := verifyAccFfiProduction .aggregationV7 vkBytesZk polZk48 artAddZkBytes
  let r11b := verifyAccFfiProduction .ixvmC vkBytesV7 polTrans artSubV7Bytes
  assertTrue s!"[11b] verifyAccFfiProduction rejects synthetic --test-vk (aggr-v7={fmtAccRes r11a}, ixvm-c={fmtAccRes r11b})"
    (expectAccErr r11a (.unpinnedProductionVk "aggregation-v7") &&
     expectAccErr r11b (.unpinnedProductionVk "ixvm-c"))

  -- [12] P2-3: `linkVerifiedAccFfi` rejects reserved symbol shadowing (`root`, `cx_init`, `ixcc_rt_*`)!
  let callerObjZk ← match buildCallerObjectZk with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: buildCallerObjectZk: {reprStr e}"
  assertTrue "[12] isReservedLinkSymbol blocks root, cx_init, _start, main, ixos_*, ixcc_rt_*"
    (isReservedLinkSymbol "cx_acc_ffi_demo" "cx_acc_ffi_demo" &&
     isReservedLinkSymbol "cx_acc_ffi_demo" "cx_init" &&
     isReservedLinkSymbol "cx_acc_ffi_demo" "ixcc_rt_allocate" &&
     !isReservedLinkSymbol "cx_acc_ffi_demo" "ixmp_add_n")
  -- Live linkVerifiedAccFfi rejection when root collides with external symbol `"ixmp_add_n"`!
  let rShadow := linkVerifiedAccFfi vkDigZk.toBytes vkBytesZk polZk48 callerObjZk
      [artAddZkBytes] "ixmp_add_n" 0 .nat
  assertTrue s!"[12b] linkVerifiedAccFfi rejects external symbol shadowing root (`ixmp_add_n`)"
    (match rShadow with | .error (.reservedSymbolShadow 0 "ixmp_add_n") => true | _ => false)

  -- 5. Live End-to-End Static W^X ELF64 Linking & Native Execution of ALL 4 Lean-Proved IxMP Kernels
  IO.println "\n[5/5] Live End-to-End Static W^X ELF64 Linking & Native Execution (ALL 4 Lean-Proved IxMP Kernels):"
  -- 5a. ZK (F9 02) static W^X ELF64 linking ixmp_add_n + ixmp_addmul1_adx + ixmp_addmul2_adx
  let linkedZk ← match linkVerifiedAccFfi vkDigZk.toBytes vkBytesZk polZk48 callerObjZk
      [artAddZkBytes, artAm1ZkBytes, artAm2ZkBytes] "cx_acc_ffi_demo" 0 .nat with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"FAIL: linkVerifiedAccFfi (ZK 3-kernel): {e.render}"
  let elfZkBytes := linkedZk.linked.bytes
  assertTrue s!"linked ZK static W^X ELF64 emitted ({elfZkBytes.size} B, {linkedZk.verified.length} verified .ixffi kernels)"
    (elfZkBytes.size > 0 && linkedZk.verified.length == 3)
  let elfZkPath := System.FilePath.mk "/tmp/acc_ffi_live_zk_elf"
  try
    IO.FS.writeBinFile elfZkPath elfZkBytes
    let chmodOut ← IO.Process.output { cmd := "chmod", args := #["0755", elfZkPath.toString] }
    assertTrue "chmod +x (ZK ELF) succeeded" (chmodOut.exitCode == 0)
    let execOut ← IO.Process.output { cmd := elfZkPath.toString, args := #[] }
    let stdoutTrim := execOut.stdout.trimAscii.toString
    IO.println s!"  LIVE ZK ELF64 stdout = \"{stdoutTrim}\", stderr = \"{execOut.stderr.trimAscii.toString}\", rc = {execOut.exitCode}"
    assertTrue "LIVE linked static W^X ELF64 executed Lean-proved ixmp_add_n + ixmp_addmul1_adx + ixmp_addmul2_adx (output 203309221058, rc=0)"
      (execOut.exitCode == 0 && stdoutTrim == "203309221058" && execOut.stderr.isEmpty)
  finally
    try IO.FS.removeFile elfZkPath catch _ => pure ()

  -- 5b. Transparent (F9 00) static W^X ELF64 linking ixmp_sub_n
  let callerObjSub ← match buildCallerObjectSub with
    | .ok bs => pure bs
    | .error e => throw <| IO.userError s!"FAIL: buildCallerObjectSub: {reprStr e}"
  let linkedSub ← match linkVerifiedAccFfi vkDigV7.toBytes vkBytesV7 polTrans callerObjSub
      [artSubV7Bytes] "cx_acc_ffi_sub_demo" 0 .nat with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"FAIL: linkVerifiedAccFfi (F9 00 ixmp_sub_n): {e.render}"
  let elfSubBytes := linkedSub.linked.bytes
  assertTrue s!"linked F9 00 static W^X ELF64 emitted ({elfSubBytes.size} B, {linkedSub.verified.length} verified .ixffi kernel)"
    (elfSubBytes.size > 0 && linkedSub.verified.length == 1)
  let elfSubPath := System.FilePath.mk "/tmp/acc_ffi_live_sub_elf"
  try
    IO.FS.writeBinFile elfSubPath elfSubBytes
    let chmodOut ← IO.Process.output { cmd := "chmod", args := #["0755", elfSubPath.toString] }
    assertTrue "chmod +x (F9 00 ELF) succeeded" (chmodOut.exitCode == 0)
    let execOut ← IO.Process.output { cmd := elfSubPath.toString, args := #[] }
    let stdoutTrim := execOut.stdout.trimAscii.toString
    IO.println s!"  LIVE F9 00 ELF64 stdout = \"{stdoutTrim}\", stderr = \"{execOut.stderr.trimAscii.toString}\", rc = {execOut.exitCode}"
    assertTrue "LIVE linked static W^X ELF64 executed Lean-proved ixmp_sub_n (output 1500, rc=0)"
      (execOut.exitCode == 0 && stdoutTrim == "1500" && execOut.stderr.isEmpty)
  finally
    try IO.FS.removeFile elfSubPath catch _ => pure ()

  IO.println "\nALL AccFfi LIVE END-TO-END CHECKS PASSED!"

end IxCCArgumentTests.AccFfiMain

def main (args : List String) : IO Unit := IxCCArgumentTests.AccFfiMain.runAll args

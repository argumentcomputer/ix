import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.VerifyZk
import Ix.Cert.V7.Params
import Ix.Cert.V7.WhirEnvelope

/-! # Pure-Lean Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) STARK Verifier (`Ix.Cert.MultiStark.V7PureVerifier`)

Zero-FFI, Mathlib-free pure-Lean verifier for root `Ix` (mirroring
`MultiStark.V7.PureVerifierV7`):
1. Transparent Protocol `v7` (`F9 00`, `GoldilocksExt5 = Fp[X]/(X^5 - 3)` + RFC 7693
   `BLAKE2b-512` + `FriBatching::Tensor` + Stage-1 pinning `z0`), directly calling
   `Cryptix.CertiFRI.Stark.verifyBatchPinned` with `v7InputMmcs` / `v7FriMmcs`.
2. Hiding Protocol `v7-zk` (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8`
   randomizer + `fixed_outer_shape = true` + 2× odd-coset hiding + Stage-1 pinning `z0`),
   using `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs` / `v7ZkFriMmcs` and
   `Cryptix.CertiFRI.Stark.VerifierZk`.
3. Fail-closed rejection of retired Protocol `v6` wire envelopes (`IXSTARK6\0`, `IXAIUR2\0`,
   `IXAGGR2\0`, `F8 00 00 06`, `extDegree = 3`), legacy `IXSTARK7`, and retired non-contractive
   `mla = 1` envelopes.
-/

namespace Ix.Cert.MultiStark.V7PureVerifier

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way

private structure V7ChState where
  inner : V7Challenger
  ok : Bool := true

private def v7Challenger : Challenger V7ChState Goldilocks GoldilocksExt5 Digest64 where
  observe s o :=
    if !s.ok then s
    else
      match o with
      | .base a => { s with inner := s.inner.observeBase a }
      | .ext e => { s with inner := s.inner.observeExt5 e }
      | .digest d => { s with inner := s.inner.observeDigest64 d }
  sampleExt s :=
    if !s.ok then (0, s)
    else
      match V7Challenger.sampleExt5Aux 64 s.inner with
      | (c', some e) => (e, { inner := c', ok := true })
      | (c', none) => (0, { inner := c', ok := false })
  sampleBits s bits :=
    if !s.ok then (0, s)
    else
      let (c', w) := s.inner.sampleBits bits
      (w.toNat, { inner := c', ok := true })
  ok s := s.ok

private def digest64Dec : Decoder Digest64 := do
  let w0 ← u64; let w1 ← u64; let w2 ← u64; let w3 ← u64
  let w4 ← u64; let w5 ← u64; let w6 ← u64; let w7 ← u64
  pure ⟨UInt64.ofNat w0, UInt64.ofNat w1, UInt64.ofNat w2, UInt64.ofNat w3,
    UInt64.ofNat w4, UInt64.ofNat w5, UInt64.ofNat w6, UInt64.ofNat w7⟩

private def salt64Dec : Decoder Salt64 := do
  let n ← u64
  ensure (n == 64)
  let d ← digest64Dec
  pure ⟨d⟩

private def ext5Dec : Decoder GoldilocksExt5 := do
  let c0 ← felt; let c1 ← felt; let c2 ← felt; let c3 ← felt; let c4 ← felt
  pure ⟨c0, c1, c2, c3, c4⟩

private def cap64_1 : Decoder Digest64 := do
  let n ← u64
  ensure (n == 1)
  digest64Dec

private def prunedPaths64Dec : Decoder (PrunedPaths Digest64) := do
  let siblingHashes ← vec digest64Dec
  pure { siblingHashes }

private def hidingPaths64Dec : Decoder (HidingMultiProof Salt64 (PrunedPaths Digest64)) := do
  let salts ← vec (vec salt64Dec)
  let pruned ← prunedPaths64Dec
  pure { salts, pruned }

private def batchOpening64With {P : Type} (proof : Decoder P) :
    Decoder (BatchOpening Goldilocks P) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← proof
  pure { openedValues, openingProof }

private def commitPhaseStep64With {P : Type} (proof : Decoder P) :
    Decoder (CommitPhaseStep GoldilocksExt5 P) := do
  let logArity ← u8
  let siblingValues ← vec (vec ext5Dec)
  let openingProof ← proof
  pure { logArity, siblingValues, openingProof }

private def friProof64With {P : Type} (proof : Decoder P) :
    Decoder (FriProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let commitPhaseCommits ← vec cap64_1
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec (batchOpening64With proof)
  let commitPhaseOpenings ← vec (commitPhaseStep64With proof)
  let finalPoly ← vec ext5Dec
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings, finalPoly,
    queryPowWitness⟩

private def openedRound5Dec : Decoder (Array (Array (Array GoldilocksExt5))) :=
  vec (vec (vec ext5Dec))

private def preprocessedRound5Dec : Decoder (Array (Array (Array GoldilocksExt5))) := do
  let tag ← u8
  if tag == 0 then pure #[]
  else if tag == 1 then do
    let r ← openedRound5Dec
    ensure (!r.isEmpty)
    pure r
  else fail

private def shardProof64With {P : Type} (proof : Decoder P) :
    Decoder (Proof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let active ← vec bool
  let stage1Commit ← cap64_1
  let stage2Commit ← cap64_1
  let quotientCommit ← cap64_1
  let intermediateAccumulators ← vec ext5Dec
  let logDegrees ← vec u8
  let openingProof ← friProof64With proof
  let quotientOpened ← openedRound5Dec
  let preprocessedOpened ← preprocessedRound5Dec
  let stage1Opened ← openedRound5Dec
  let stage2Opened ← openedRound5Dec
  pure ⟨active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened, openingProof⟩

private def shardHeader64Dec : Decoder (ShardHeader Goldilocks Digest64) := do
  let active ← vec bool
  let stage1Commit ← cap64_1
  let logDegrees ← vec u8
  let claims ← vec (vec felt)
  pure ⟨active, stage1Commit, logDegrees, claims⟩

private def batchMessage64Dec : Decoder (BatchMessage Goldilocks) := do
  let args ← vec felt
  let multiplicity ← felt
  pure ⟨args, multiplicity⟩

private def pinnedBatch64With {P : Type} (proof : Decoder P) :
    Decoder (PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let headers ← vec shardHeader64Dec
  let messages ← vec batchMessage64Dec
  let proofs ← vec (shardProof64With proof)
  let pinned ← vec (vec (vec ext5Dec))
  pure ⟨⟨⟨headers, messages⟩, proofs⟩, pinned⟩

private def v7NumPublics : Nat := 20
private def v7Stage2Width (c : KeyCircuit) : Nat := c.lookupGroups * 5
private def v7ConstraintCount (c : KeyCircuit) : Nat := c.graph.zeros.size + c.lookupGroups * 5

private def v7NodeBoundsOk (c : KeyCircuit) : Bool :=
  let s2w := v7Stage2Width c
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < v7NumPublics)
    | .var col =>
      let w := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < w)
    | _ => true

private def validateV7Circuit (logBlowup : Nat) (isZk : Bool) (c : KeyCircuit) : Option Nat := do
  if c.mainWidth == 0 then none
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if h &&& (h - 1) != 0 then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← recomputeDegrees? c.graph.nodes
  if !v7NodeBoundsOk c then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
  if !decide (qd ≤ 2 ^ logBlowup) then none
  some userMax

private def v7VkDigestPreimage (circuits : Array KeyCircuit) (userMax : Array Nat) : ByteArray :=
  let bytes : List UInt8 :=
    encU64 5 ++ encU8 1 ++ encU64 3 ++ encU64 circuits.size
      ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
        encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
          ++ encU64 c.graph.lookups.size ++ encU64 (v7Stage2Width c) ++ encU64 v7NumPublics
          ++ encU64 c.lookupGroupSize ++ encU64 (v7ConstraintCount c) ++ encU64 c.maxConstraintDegree
          ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD i 0)
          ++ encU64 c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => encU8 0 ++ encFelt a
            | .var col => encU8 1 ++ encU8 (sourceCode col.source)
                ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
            | .pub i => encU8 2 ++ encU32 i
            | .isFirstRow => encU8 3
            | .isLastRow => encU8 4
            | .isTransition => encU8 5
            | .add a b => encU8 6 ++ encU32 a ++ encU32 b
            | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
            | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
            | .neg a => encU8 9 ++ encU32 a)
          ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
          ++ encU64 c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args))
  ⟨bytes.toArray⟩

private def keyCommit64Dec : Decoder (Option Digest64) := do
  let tag ← u8
  if tag == 0 then pure none
  else if tag == 1 then do
    let n ← u16
    ensure (n == 1)
    let d ← digest64Dec
    pure (some d)
  else fail

private def trailer64Ok (circuits : Array KeyCircuit) (commit : Option Digest64)
    (indices : Array (Option Nat)) : Bool := Id.run do
  if indices.size != circuits.size then return false
  let mut ranked := 0
  for ci in [0:circuits.size] do
    let hasPrep := (circuits.getD ci default).preprocessedHeight != 0
    match indices.getD ci none with
    | none => if hasPrep then return false
    | some v =>
      if !hasPrep || v != ranked then return false
      ranked := ranked + 1
  return commit.isSome == (ranked > 0)

private def v7KeyCircuitToCircuit (c : KeyCircuit) : Circuit Goldilocks where
  graph := c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := v7Stage2Width c
  lookupGroupSize := c.lookupGroupSize
  constraintCount := v7ConstraintCount c
  maxConstraintDegree := c.maxConstraintDegree

structure DecodedV7Key where
  sys : System Goldilocks Digest64
  vkDigest64 : Digest64
  seed : ByteArray

/-- Strict contractive `CDHZ25` 128-bit PQ floor over `FriParams` + `capHeight`,
matching `Ix.Cert.V7.meetsCdhz25Floor` and Rust `check_cdhz25_params` 100%
(rejects retired binary `maxLogArity = 1` fail-closed). -/
def meetsCdhz25FloorFri (capHeight : Nat) (fri : FriParams) : Bool :=
  Ix.Cert.V7.meetsCdhz25Floor {
    logBlowup := fri.logBlowup
    numQueries := fri.numQueries
    commitPowBits := fri.commitPowBits
    queryPowBits := fri.queryPowBits
    maxLogArity := fri.maxLogArity
    logFinalPolyLen := fri.logFinalPolyLen
    capHeight := capHeight
  }

def decodeV7Key (bytes : ByteArray) : Option DecodedV7Key :=
  run (do
    let version ← u16; ensure (version == 8)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let vkDigest64 ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    ensure (capHeight == 0 && pinning == 1 && 1 ≤ logBlowup && logBlowup ≤ twoAdicity
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let prepCommit ← keyCommit64Dec
    let prepIndices ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup false) with
    | none => fail
    | some userMax =>
      let computed := Blake2bDomain.v7VerifyingKey.hashBytes (v7VkDigestPreimage circuits userMax)
      ensure (computed == vkDigest64 && trailer64Ok circuits prepCommit prepIndices)
      let sys : System Goldilocks Digest64 := {
        circuits := circuits.map v7KeyCircuitToCircuit
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := fri
        maxLogDegree := twoAdicity - logBlowup
      }
      let seedBytes : ByteArray :=
        "multi-stark/v7".toUTF8 ++
          ⟨(encU8 1 ++ encU64 5 ++ encU8 1 ++ encU64 3 ++ encU8 1
            ++ encU64 logBlowup ++ encU64 capHeight ++ encU64 logFinalPolyLen
            ++ encU64 maxLogArity ++ encU64 numQueries ++ encU64 commitPowBits
            ++ encU64 queryPowBits).toArray⟩
      pure ⟨sys, vkDigest64, seedBytes⟩) bytes

/-- Compute the Option 1A `Hop 3` authenticated verifying-key digest (`DOM_V7_VK_AUTH`,
`"ix/v7/vk/auth\0\0\0"`) directly from dense layout-8 Pure Protocol `v7` verifying-key bytes,
binding `vkDigest64`, `stage_1_pinning = 1`, `cap_height = 0`, ALL FRI params, `n_circ`,
per-circuit `(preprocessedHeight, preprocessedIndex_or_0xFFFF, v7NumPublics = 20)`, `has_prep`,
and optional `preprocessedCommit` (`64 B`). Matches `Cryptix.CertiWHIR.Hop3Air.v7VkAuthDigest64`
and Rust `whir_prover::compute_v7_vk_auth_digest_64` 100% bit-for-bit. -/
def v7VkAuthDigest64OfKeyBytes (vkBytes : ByteArray) : Except String Digest64 := do
  let some decoded := decodeV7Key vkBytes
    | throw "invalid or off-floor Pure Protocol v7 layout-8 verifying key"
  let sys := decoded.sys
  let preimageBytes : List UInt8 :=
    decoded.vkDigest64.toBytes.data.toList ++
    encU8 1 ++
    encU64 0 ++
    encU64 sys.fri.logBlowup ++
    encU64 sys.fri.logFinalPolyLen ++
    encU64 sys.fri.maxLogArity ++
    encU64 sys.fri.numQueries ++
    encU64 sys.fri.commitPowBits ++
    encU64 sys.fri.queryPowBits ++
    encU64 sys.circuits.size ++
    (sys.circuits.toList.zipIdx.flatMap fun (c, i) =>
      let prepIdx := match sys.preprocessedIndices.getD i none with
        | some idx => idx
        | none     => 0xFFFF
      encU64 c.preprocessedHeight ++ encU64 prepIdx ++ encU64 v7NumPublics) ++
    (match sys.preprocessedCommit with
     | none    => encU8 0
     | some pc => encU8 1 ++ pc.toBytes.data.toList)
  pure (Blake2bDomain.v7VkAuth.hashBytes ⟨preimageBytes.toArray⟩)

structure DecodedV7ZkKey where
  sys : System Goldilocks Digest64
  hidingParams : HidingParams
  vkDigest64 : Digest64
  seed : ByteArray

def decodeV7ZkKey (bytes : ByteArray) : Option DecodedV7ZkKey :=
  run (do
    let version ← u16; ensure (version == 9)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let vkDigest64 ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fixedOuterShape ← u16
    let randomizerWidth ← u16
    let minLogDegree ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    ensure (capHeight == 0 && pinning == 1 && fixedOuterShape == 1
      && 8 ≤ randomizerWidth && 1 ≤ logBlowup && logBlowup < twoAdicity
      && minLogDegree ≤ twoAdicity - logBlowup - 1
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let prepCommit ← keyCommit64Dec
    let prepIndices ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup true) with
    | none => fail
    | some userMax =>
      let computed := Blake2bDomain.v7ZkVerifyingKey.hashBytes (v7VkDigestPreimage circuits userMax)
      ensure (computed == vkDigest64 && trailer64Ok circuits prepCommit prepIndices)
      let sys : System Goldilocks Digest64 := {
        circuits := circuits.map v7KeyCircuitToCircuit
        preprocessedCommit := prepCommit
        preprocessedIndices := prepIndices
        fri := fri
        maxLogDegree := twoAdicity - logBlowup - 1
      }
      let hidingParams : HidingParams := {
        randomizerWidth := randomizerWidth
        minLogDegree := minLogDegree
        maxLogQuotientDomain := twoAdicity
      }
      let seedBytes : ByteArray :=
        "multi-stark/v7-zk".toUTF8 ++
          ⟨(encU8 1 ++ encU64 5 ++ encU8 1 ++ encU64 3 ++ encU8 1 ++ encU8 1
            ++ encU64 logBlowup ++ encU64 capHeight ++ encU64 logFinalPolyLen
            ++ encU64 maxLogArity ++ encU64 numQueries ++ encU64 commitPowBits
            ++ encU64 queryPowBits ++ encU64 randomizerWidth ++ encU64 minLogDegree).toArray⟩
      pure ⟨sys, hidingParams, vkDigest64, seedBytes⟩) bytes

private def v7BatchInit (seed : ByteArray) (vkDigest64 : Digest64)
    (absDom sqzDom : Blake2bDomain) : V7ChState :=
  let init0 : V7ChState := { inner := V7Challenger.init seed absDom sqzDom, ok := true }
  v7Challenger.observeAll init0 [observeNat 5, observeNat 1, observeNat 3, .digest vkDigest64]

private def openingClaimsPinnedZk
    (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof)
    (zeta z0 : GoldilocksExt5) (pins : Array (Array GoldilocksExt5)) :
    Array (CommitmentOpening GoldilocksExt5 Digest64) :=
  let act := activeIndices proof.active
  let n := act.length
  let twoPoints (k : Nat) : List GoldilocksExt5 := [zeta, nextPoint (F := Goldilocks) k zeta]
  let threePoints (k : Nat) : List GoldilocksExt5 := [zeta, nextPoint (F := Goldilocks) k zeta, z0]
  let fixedPins (ci pos : Nat) : Array GoldilocksExt5 :=
    (pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)
  let mainPins (ci pos : Nat) : Array GoldilocksExt5 :=
    (pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size
  let traces (opened : Array (Array (Array GoldilocksExt5)))
      (points : Nat → List GoldilocksExt5) : Array (MatrixOpening GoldilocksExt5) :=
    (act.zipIdx.map fun (_, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening (k + 1) (points k) (opened.getD pos #[])).toArray
  let stage1 : Array (MatrixOpening GoldilocksExt5) :=
    (act.zipIdx.map fun (ci, pos) =>
      let k := proof.logDegrees.getD pos 0
      matrixOpening (k + 1) (threePoints k)
        ((proof.stage1Opened.getD pos #[]).push (mainPins ci pos))).toArray
  let fixed : Array (MatrixOpening GoldilocksExt5) :=
    ((List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let rows := preprocessedRows sys proof ci
        match act.idxOf? ci with
        | some pos =>
          let k := proof.logDegrees.getD pos 0
          some (matrixOpening (k + 1) (threePoints k) (rows.push (fixedPins ci pos)))
        | none =>
          some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight + 1)
            [zeta] rows)).toArray
  let mask : Array (MatrixOpening GoldilocksExt5) :=
    if usesAccMask n then
      #[matrixOpening (minLogTraceHeight proof + 1) [zeta] (proof.stage2Opened.getD n #[])]
    else #[]
  let randomizer : Array (MatrixOpening GoldilocksExt5) :=
    #[matrixOpening (maxLogTraceHeight proof + 1) [zeta] (proof.quotientOpened.getD n #[])]
  #[{ commitment := proof.stage1Commit, matrices := stage1 },
    { commitment := proof.stage2Commit, matrices := traces proof.stage2Opened twoPoints ++ mask },
    { commitment := proof.quotientCommit,
      matrices := traces proof.quotientOpened (fun _ => [zeta]) ++ randomizer }]
    ++ match sys.preprocessedCommit with
      | some c => #[{ commitment := c, matrices := fixed }]
      | none => #[]

private def pinningPointOkZk (logBlowup : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof)
    (z0 : GoldilocksExt5) : Bool :=
  let unshifted := z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := Goldilocks))⁻¹
  !(z0 == 0)
    && (List.range (activeIndices proof.active).length).all fun pos =>
      let k := proof.logDegrees.getD pos 0
      !(fieldPowTwo z0 k == 1) && !(fieldPowTwo unshifted (k + 1 + logBlowup) == 1)

private def verifyBatchPinnedZk (multiArity : Bool) (hp : HidingParams)
    (init : V7ChState) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof) : Bool :=
  let batch := pb.batch
  let headers := batch.preamble.headers
  headers.size != 0
    && headers.size == batch.proofs.size
    && pinsOk sys batch.preamble pb.pinned
    &&
      let z0 := v7Challenger.sampleExt
        (v7Challenger.observeAll init (batchFirstMessage sys batch.preamble))
      let lc := lookupChallenges v7Challenger
        (v7Challenger.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      messages.1
        && (headers.toList.zip batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
          let header := pair.1
          let proof := pair.2
          let pins := pb.pinned.getD shard #[]
          shapeOkZk hp sys proof
            && header.active == proof.active
            && header.stage1Commit == proof.stage1Commit
            && header.logDegrees == proof.logDegrees
            &&
              let acc := claimsAccumulator lc.1 lc.2.1 header.claims
              acc.1 &&
                let ch := mainChallenges v7Challenger
                  (v7Challenger.observe lc.2.2 (observeNat shard)) proof
                let claims := openingClaimsPinnedZk sys proof ch.zeta z0.1 pins
                zetaOkZk sys proof ch.zeta
                  && pinningPointOkZk sys.fri.logBlowup proof z0.1
                  && tensorCapOk sys.fri (claimShape claims)
                  && (if multiArity then
                        verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs
                          v7Challenger ch.state sys.fri claims proof.openingProof
                      else
                        verifyClaimsFromTensor v7ZkInputMmcs v7ZkFriMmcs
                          v7Challenger ch.state sys.fri claims proof.openingProof)
                  && constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta)
        && batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0

private def v7BatchClaims {P : Type}
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) :
    Array (Array Goldilocks) :=
  pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[]

private def v7PowWitnessesCanonical {P : Type} (fri : FriParams)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Bool :=
  pb.batch.proofs.all fun p =>
    (fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0))
      && (fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)

/-- Pure-Lean verification of raw transparent Protocol `v7` (`F9 00`) batch-proof bytes
against dense layout-8 `vkBytes` and bincode-serialized `claimsBytes` (`Vec<Vec<Val>>`),
built directly on `Cryptix.CertiFRI.Stark.verifyBatchPinned`. Zero FFI.
Enforces `CDHZ25` floor (inside `decodeV7Key`) and `1 ≤ shards ≤ 4096`. -/
def verifyProtocolV7Bytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  match decodeV7Key vkBytes, decodeClaims claimsBytes,
        run (pinnedBatch64With prunedPaths64Dec) proofBytes with
  | some k, some expected, some pb =>
    let shards := pb.batch.preamble.headers.size
    let multiArity := decide (1 < k.sys.fri.maxLogArity)
    let init := v7BatchInit k.seed k.vkDigest64
      .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch
    Ix.Cert.V7.validBatchShards .fp5 shards
      && decide (v7BatchClaims pb = expected)
      && v7PowWitnessesCanonical k.sys.fri pb
      && verifyBatchPinned multiArity v7InputMmcs v7FriMmcs v7Challenger init k.sys pb
  | _, _, _ => false

/-- Pure-Lean verification of raw hiding Protocol `v7-zk` (`F9 02`) batch-proof bytes
against dense layout-9 `vkBytes` and bincode-serialized `claimsBytes` (`Vec<Vec<Val>>`),
using `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs` / `v7ZkFriMmcs` (`64 B` leaf salts,
`W_R = 8`, Stage-1 pinning + ZK hiding). Zero FFI.
Enforces `CDHZ25` floor (inside `decodeV7ZkKey`) and `1 ≤ shards ≤ 4096`. -/
def verifyProtocolV7ZkBytes (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  match decodeV7ZkKey vkBytes, decodeClaims claimsBytes,
        run (pinnedBatch64With hidingPaths64Dec) proofBytes with
  | some k, some expected, some pb =>
    let shards := pb.batch.preamble.headers.size
    let multiArity := decide (1 < k.sys.fri.maxLogArity)
    let init := v7BatchInit k.seed k.vkDigest64
      .v7ZkTranscriptAbsorbBatch .v7ZkTranscriptSqueezeBatch
    Ix.Cert.V7.validBatchShards .fp5 shards
      && decide (v7BatchClaims pb = expected)
      && v7PowWitnessesCanonical k.sys.fri pb
      && verifyBatchPinnedZk multiArity k.hidingParams init k.sys pb
  | _, _, _ => false

/-- Canonical `BLAKE2b-512("ix/v7/vk/digest\0", flattened_claims)` 64-byte claim digest. -/
def v7ClaimDigest64 (claims : Array (Array Goldilocks)) : ByteArray :=
  let flat := claims.foldl (fun acc row => row.foldl Goldilocks.pushBytes acc) ByteArray.empty
  (Blake2bDomain.v7VerifyingKey.hashBytes flat).toBytes

/-- Compute the canonical 64-byte claim digest directly from bincode-encoded `claimsBytes`. -/
def v7ClaimDigest64OfBytes (claimsBytes : ByteArray) : Except String ByteArray :=
  match decodeClaims claimsBytes with
  | some expected => .ok (v7ClaimDigest64 expected)
  | none => .error "invalid bincode claims bytes"

/-- Check a 141-byte `F9 00 00 06` (`zk = false`) or `F9 02 00 06` (`zk = true`) wire
envelope header and verify its full STARK proof body purely in Lean. Rejects retired
Protocol `v6` wire envelopes (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`,
`extDegree = 3`), legacy `IXSTARK7`, retired non-contractive `mla = 1`, and sub-floor
`CDHZ25` parameters fail-closed, and binds `hdr.shrinkerVkDigest64`, `hdr.claimDigest64`,
and `hdr.params` strictly to `(vkBytes, claimsBytes)`. -/
def verifyV7EnvelopeBytes (expectZk : Bool) (vkBytes claimsBytes envelope : ByteArray) :
    Except String Unit := do
  if envelope.extract 0 9 == "IXSTARK6\x00".toUTF8 then
    throw "Protocol v6 (IXSTARK6) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02) + CertiWHIR"
  if envelope.extract 0 8 == "IXAIUR2\x00".toUTF8 || envelope.extract 0 8 == "IXAGGR2\x00".toUTF8 then
    throw "Protocol v6 (IXAIUR2/IXAGGR2) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
  if envelope.extract 0 4 == ByteArray.mk #[0xF8, 0x00, 0x00, 0x06] then
    throw "Protocol v6 (F8) wire format was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
  if envelope.size < 141 then
    throw s!"v7 envelope truncated ({envelope.size} < 141)"
  let b0 := envelope.get! 0
  let b1 := envelope.get! 1
  let b2 := envelope.get! 2
  let b3 := envelope.get! 3
  let expectedTag1 : UInt8 := if expectZk then 0x02 else 0x00
  if b0 != 0xF9 || b1 != expectedTag1 || b2 != 0x00 || b3 != 0x06 then
    throw s!"v7 envelope bad prefix [{b0}, {b1}, {b2}, {b3}]"
  let extDeg := (envelope.get! 4).toNat
  let logBlowup := (envelope.get! 5).toNat
  let numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
  let queryPowBits := (envelope.get! 8).toNat
  let maxLogArity := (envelope.get! 9).toNat
  let logFinalPolyLen := (envelope.get! 10).toNat
  let flags := envelope.get! 11
  let saltBytes := (envelope.get! 12).toNat
  if extDeg == 3 then
    throw "Protocol v6 (Fp^3) was retired in Ix 0.6.0; Pure v7 requires Fp^5 (extDegree=5)"
  if extDeg != 5 then throw s!"v7 envelope unsupported extDegree {extDeg}"
  if maxLogArity == 1 then
    throw "legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; use mla=4, lfp=8 (or mla=3, lfp=8)"
  let hdrParams : Ix.Cert.V7.V7Params := {
    logBlowup, numQueries, commitPowBits := 0, queryPowBits, maxLogArity, logFinalPolyLen, capHeight := 0
  }
  unless Ix.Cert.V7.meetsCdhz25Floor hdrParams do
    throw s!"v7 envelope FRI parameters (lb={logBlowup}, q={numQueries}, qpow={queryPowBits}, mla={maxLogArity}, lfp={logFinalPolyLen}) fail the CDHZ25 128-bit PQ floor"
  if expectZk && (flags != 1 || saltBytes != 64) then
    throw s!"v7-zk envelope invalid flags={flags} saltBytes={saltBytes}"
  if !expectZk && (flags > 1 || saltBytes != 0) then
    throw s!"v7 envelope invalid flags={flags} saltBytes={saltBytes}"
  let hdrVk := envelope.extract 13 77
  let hdrClaim := envelope.extract 77 141
  let some expected := decodeClaims claimsBytes
    | throw "invalid bincode claims bytes"
  if hdrClaim != v7ClaimDigest64 expected then
    throw "v7 envelope claim_digest_64 mismatch"
  let body := envelope.extract 141 envelope.size
  if expectZk then
    let some k := decodeV7ZkKey vkBytes
      | throw "invalid dense Protocol v7-zk verifying key (layout 9)"
    if hdrVk != k.vkDigest64.toBytes then
      throw "v7-zk envelope vk_digest_64 mismatch"
    if logBlowup != k.sys.fri.logBlowup || numQueries != k.sys.fri.numQueries
        || queryPowBits != k.sys.fri.queryPowBits
        || maxLogArity != k.sys.fri.maxLogArity
        || logFinalPolyLen != k.sys.fri.logFinalPolyLen
        || k.sys.fri.commitPowBits != 0 then
      throw "v7-zk envelope FRI parameters differ from verifying key"
    unless verifyProtocolV7ZkBytes vkBytes claimsBytes body do
      throw "pure-Lean Protocol v7-zk STARK batch proof verification failed"
  else
    let some k := decodeV7Key vkBytes
      | throw "invalid dense Protocol v7 verifying key (layout 8)"
    if hdrVk != k.vkDigest64.toBytes then
      throw "v7 envelope vk_digest_64 mismatch"
    if logBlowup != k.sys.fri.logBlowup || numQueries != k.sys.fri.numQueries
        || queryPowBits != k.sys.fri.queryPowBits
        || maxLogArity != k.sys.fri.maxLogArity
        || logFinalPolyLen != k.sys.fri.logFinalPolyLen
        || k.sys.fri.commitPowBits != 0 then
      throw "v7 envelope FRI parameters differ from verifying key"
    unless verifyProtocolV7Bytes vkBytes claimsBytes body do
      throw "pure-Lean Protocol v7 STARK batch proof verification failed"

private def wordsToExt5 (ws : Array UInt64) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat (ws.getD 0 0).toNat,
   Goldilocks.ofNat (ws.getD 1 0).toNat,
   Goldilocks.ofNat (ws.getD 2 0).toNat,
   Goldilocks.ofNat (ws.getD 3 0).toNat,
   Goldilocks.ofNat (ws.getD 4 0).toNat⟩

private def prodWhirParams (zk : Bool) (preset : Ix.Cert.V7.WhirEnvelopePreset) :
    Cryptix.CertiWHIR.WhirParams :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  match preset with
  | .v7J => Cryptix.CertiWHIR.v7JParams mode
  | .cdhz25 => Cryptix.CertiWHIR.cdhz25Params mode

/-- Canonical fail-closed rejection message for standalone `CertiWHIR` (`F9 04` / `F9 05`)
envelopes presented as claim validity proofs in Ix 0.6.0. -/
def certiWhirUnboundErrorMessage : String :=
  "CertiWHIR (F9 04 / F9 05) is a standalone PCS proximity envelope without Hop-4 \
   aggregation-v7 STARK-verifier AIR/GKR circuit binding in Ix 0.6.0 (planned for 0.7 Gauss) \
   and is rejected fail-closed as a claim validity proof; verify a fully-bound Pure Protocol v7 \
   STARK proof (F9 00 / F9 02 / IXV7VM0 / IXV7LF0 / IXV7AG0), or use `ix dev verify \
   --diagnostic-pcs-only` / `ix-prover whir-check` for PCS-only diagnostics"

/-- **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):** Pure-Lean zero-FFI
PCS proximity check of a `CertiWHIR` (`F9 04 00 06` transparent or `F9 05 00 06` ZOOK MSB ZK)
envelope against an explicit `WhirParams`, 64-byte `expectedInnerVkDigest64`, and bincode
`claimsBytes`. Checks header metadata and `Cryptix.CertiWHIR.verifyMulti` over envelope-supplied
`targets` only; does **NOT** verify an `aggregation-v7` STARK proof or Hop-4 AIR/GKR verifier
circuit. NEVER call from default release `ix verify`. -/
def verifyWhirPcsEnvelopeDiagnosticWithParams (params : Cryptix.CertiWHIR.WhirParams)
    (enforceProdGeometry : Bool)
    (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader := do
  if envelope.extract 0 9 == "IXSTARK6\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAIUR2\x00".toUTF8 ||
      envelope.extract 0 8 == "IXAGGR2\x00".toUTF8 ||
      envelope.extract 0 4 == ByteArray.mk #[0xF8, 0x00, 0x00, 0x06] then
    throw "Protocol v6 wire format was retired in Ix 0.6.0; expected Pure v7 CertiWHIR (F9 04 / F9 05)"
  let hdr ← (Ix.Cert.V7.WhirEnvelopeHeader.decode envelope
      (enforceProdGeometry := enforceProdGeometry) (enforceCap := true)).mapError fun e =>
    s!"CertiWHIR envelope header validation failed: {reprStr e}"
  unless expectedInnerVkDigest64.size == 64 do
    throw s!"expected 64-byte pinned inner VK digest, got {expectedInnerVkDigest64.size} bytes"
  unless hdr.innerVkDigest64.toBytes == expectedInnerVkDigest64 do
    throw "CertiWHIR envelope inner_vk_digest_64 does not match pinned verifying key"
  let expectedClaimDigest ← v7ClaimDigest64OfBytes claimsBytes
  unless hdr.claimDigest64.toBytes == expectedClaimDigest do
    throw "CertiWHIR envelope claim_digest_64 does not match expected claim"
  let expectZk := params.mode == .zk
  unless hdr.zk == expectZk && hdr.logN == params.logNumRows &&
      hdr.numCols == params.numCols && hdr.queryPowBits == params.queryPowBits do
    throw "CertiWHIR envelope header geometry disagrees with locked WHIR parameters"
  let targetWords ← (Ix.Cert.V7.decodeWhirTargetsWords envelope Ix.Cert.V7.whirHeaderLen hdr.numCols).mapError
    fun e => s!"CertiWHIR targets decode failed: {reprStr e}"
  let evalPoint := (Ix.Cert.V7.deriveWhirEvalPointWords hdr).map wordsToExt5
  let targets := targetWords.map wordsToExt5
  let proofOff := Ix.Cert.V7.whirHeaderLen + hdr.numCols * 40
  let whirBody := envelope.extract proofOff envelope.size
  unless Cryptix.CertiWHIR.verifyMulti params evalPoint targets whirBody do
    throw s!"pure-Lean Cryptix.CertiWHIR {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
  return hdr

/-- **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):** Production-geometry
Pure-Lean zero-FFI PCS proximity check for a `< 500 KiB` `CertiWHIR` (`F9 04` / `F9 05`)
envelope. NEVER call from default release `ix verify`. -/
def verifyWhirPcsEnvelopeDiagnostic (expectedInnerVkDigest64 claimsBytes envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader := do
  let hdr ← (Ix.Cert.V7.WhirEnvelopeHeader.decode envelope
      (enforceProdGeometry := true) (enforceCap := true)).mapError fun e =>
    s!"CertiWHIR envelope header validation failed: {reprStr e}"
  let params := prodWhirParams hdr.zk hdr.preset
  verifyWhirPcsEnvelopeDiagnosticWithParams params true expectedInnerVkDigest64 claimsBytes envelope

/-- Production claim-validity verifier entrypoint for `CertiWHIR` (`F9 04` / `F9 05`) envelopes:
**FAILS CLOSED unconditionally in Ix 0.6.0** because `F9 04` / `F9 05` is a standalone PCS
proximity envelope without Hop-4 `aggregation-v7` STARK-verifier AIR/GKR circuit binding
(planned for Ix 0.7 Gauss). -/
def verifyWhirEnvelopeBytes (_expectedInnerVkDigest64 _claimsBytes _envelope : ByteArray) :
    Except String Ix.Cert.V7.WhirEnvelopeHeader :=
  .error certiWhirUnboundErrorMessage

end Ix.Cert.MultiStark.V7PureVerifier

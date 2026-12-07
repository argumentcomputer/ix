import CertiFriP3.VerifyBytes
import Ix.Aiur.Parameters

/-! # Pure-Lean Pinned Protocol `v6` Multi-STARK Verifier (`Ix.Cert.MultiStark.PinnedVerifier`)

Module `Ix.Cert.MultiStark.PinnedProductionVerifier`. Its declarations keep the namespace
`Ix.Cert.MultiStark.PinnedVerifier`; the module `Ix.Cert.MultiStark.PinnedVerifier` is a
different verifier (namespace `Ix.Cert.MultiStark.Pinned`, the `ix verify` default,
`Pinned.verifyBatchBytesPinned`). This one runs CertiFRI's `Profile.verifyBytesPinned` under
`runtimeProfile`; the Release 0.5 audit (`Ix.Cert.Release05.SecurityAudit`) pins the CertiFRI
theorems for that function.

Mathlib-free, zero-FFI byte-level verifier for **Release 0.5 pinned Protocol `v6`**
(`Goldilocks^3`, 32-byte `BLAKE3-256`, `FriBatching::Tensor`, `stage_1_pinning = 1`) batch proofs,
built directly on `CertiFri.Stark.Profile.verifyBytesPinned` (`CertiFriP3/VerifyBytes.lean`) and
supporting both:
- **Inner binary `v6`** (`maxLogArity = 1`, `logFinalPolyLen = 0`: IxVM, recursion, aggregation), and
- **Multi-arity 8-ary EP1** (`maxLogArity = 3`, `logFinalPolyLen = 8`: transparent
  `compact400KBBalanced`, `compact400KBFast`, and `ultraCompact400KBZk`).

Enforces Ix's full application-level preamble policy (`validate_preamble`) on the decoded verifying
key and batch messages (`CertiFri.P3.Wire.pinnedBatchMessagesOf`):
1. `stage_1_pinning == true` and `cap_height == 0`.
2. Parameter security floor: `Aiur.meetsSecurityFloor` for inner binary `v6` (`maxLogArity = 1`),
   or concrete EP1 transparent 8-ary parameter floor (`logBlowup = 4`, `logFinalPolyLen = 8`,
   `maxLogArity = 3`, `(numQueries ≥ 58 ∧ queryPowBits ≥ 28) ∨ (numQueries ≥ 62 ∧ queryPowBits ≥ 24) ∨ (numQueries ≥ 55 ∧ queryPowBits ≥ 30)`)
   for multi-arity keys (unless `allowBelowFloor = true` for toy fixtures).
3. `1 ≤ headers.size ≤ 2^16` (`MAX_BATCH_SHARDS`), per-circuit `lookups.size < 2^24`
   (`MAX_CIRCUIT_LOOKUPS`), and strict zero-PoW witness admissibility (`powWitnessesAdmissible`).
4. `MEMSEG = 16` closure-pair validation (`checkClosurePairs`: paired `(-1, [16, w, a])`,
   `(+1, [16, w, b])` with strict `a < b < p`, ascending non-overlapping intervals, declared ROM
   widths, and `numPairs ≤ shards * romWidths.size`).
5. Exact Rust-parity `K`-lane logical row-weight accounting (`validateWeightedBatchRowsFull`:
   `Σ (2^ld * weight(c)) ≤ 2^39` across `CALL`-pull vectorized chips and segmented/unsegmented
   `<ROM:w>` circuits).
6. Exact `CertiFri.Stark.Profile.verifyBytesPinned` verification (including active-preprocessed
   circuit enforcement when `allowInactivePrep = false`, Tier-2 tensor challenge cap
   `kCol + kOpen ≤ 32`, and exact claim + message binding).
-/

namespace Ix.Cert.MultiStark.PinnedVerifier

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

/-- Maximum total weighted batch rows (`2^39`). -/
def MAX_BATCH_ROWS : Nat := 1 <<< 39

/-- Maximum lookups per circuit (`< 2^24`). -/
def MAX_CIRCUIT_LOOKUPS : Nat := 1 <<< 24

/-- Maximum shard count (`1 ≤ shards ≤ 2^16`). -/
def MAX_BATCH_SHARDS : Nat := 1 <<< 16

/-- Maximum number of `MEMSEG = 16` closure pairs (`2^16` pairs). -/
def MAX_CLOSURE_PAIRS : Nat := 1 <<< 16

/-- Maximum claims per shard admitted in the runtime profile bounds. -/
def MAX_SHARD_CLAIMS : Nat := 1 <<< 24

/-- Maximum length of a single claim or message in the runtime profile bounds. -/
def MAX_ITEM_LEN : Nat := 1 <<< 16

/-- Aiur LogUp `CALL` channel tag. -/
def CALL_CHANNEL : Nat := 1

/-- Aiur LogUp `ROM` channel tag. -/
def ROM_CHANNEL : Nat := 2

/-- Aiur LogUp `MEMSEG` channel tag. -/
def MEMSEG_CHANNEL : Nat := 16

/-- `C6` vectorized ROM lane schedule: 8 lanes for `w ≤ 4`, 4 lanes for `5 ≤ w ≤ 12`, 1 otherwise. -/
def romLanes (w : Nat) : Nat :=
  if w ≤ 4 then 8
  else if w ≤ 12 then 4
  else 1

/-- Extract the `MEMSEG = 16` ROM payload width from a circuit, if present. -/
def circuitMemsegWidth? (c : KeyCircuit) : Option Nat := Id.run do
  for lk in c.graph.lookups do
    if lk.args.size == 3 then
      match lk.args[0]?, lk.args[1]? with
      | some tagId, some wId =>
        match c.graph.nodes[tagId]?, c.graph.nodes[wId]? with
        | some (Node.const tagVal), some (Node.const wVal) =>
          if tagVal.val.toNat == MEMSEG_CHANNEL then
            return some wVal.val.toNat
        | _, _ => pure ()
      | _, _ => pure ()
  return none

/-- Extract the ROM payload width from a `<ROM:w>` circuit, either segmented (`MEMSEG = 16`)
or unsegmented (`ROM = 2`). Exact parity with `crates/aiur/src/trace/stark/batch.rs`. -/
def circuitRomWidthFull? (c : KeyCircuit) : Option Nat :=
  match circuitMemsegWidth? c with
  | some w => some w
  | none =>
    if c.preprocessedHeight != 0 || c.graph.lookups.isEmpty then none
    else Id.run do
      let mut romWidth : Option Nat := none
      for lk in c.graph.lookups do
        match c.graph.nodes[lk.multiplicity]? with
        | some (Node.neg _) => pure ()
        | _ => return none
        if lk.args.size < 3 then return none
        let some a0 := lk.args[0]? | return none
        let some a1 := lk.args[1]? | return none
        match c.graph.nodes[a0]?, c.graph.nodes[a1]? with
        | some (Node.const ch), some (Node.const wVal) =>
          if ch.val.toNat != ROM_CHANNEL then return none
          let w := wVal.val.toNat
          if w + 3 != lk.args.size then return none
          match romWidth with
          | none => romWidth := some w
          | some prev => if prev != w then return none
        | _, _ => return none
      return romWidth

/-- True iff `lk` is a `CALL`-channel receive pull: multiplicity is `Neg (Var Main Current _)`
and `args[0]` is `Const CALL_CHANNEL`. -/
def isCallPullLookup (c : KeyCircuit) (lk : Lookup) : Bool :=
  let multOk := match c.graph.nodes[lk.multiplicity]? with
    | some (Node.neg inner) =>
      match c.graph.nodes[inner]? with
      | some (Node.var col) => col.source == .main && !col.next
      | _ => false
    | _ => false
  let chOk := match lk.args[0]? with
    | some a0 =>
      match c.graph.nodes[a0]? with
      | some (Node.const tag) => tag.val.toNat == CALL_CHANNEL
      | _ => false
    | none => false
  multOk && chOk

/-- Logical entry weight per row of `c` for `MAX_BATCH_ROWS` (`2^39`) accounting. -/
def circuitRowWeightFull (c : KeyCircuit) : Nat :=
  if c.preprocessedHeight != 0 then 1
  else
    match circuitRomWidthFull? c with
    | some w =>
      let k := romLanes w
      let expectedLookups := if (circuitMemsegWidth? c).isSome then k + 2 else k
      if decide (k > 1) && (c.graph.lookups.size == expectedLookups) &&
          (c.mainWidth == 1 + k * (w + 2)) then k
      else 1
    | none =>
      let callPulls := c.graph.lookups.foldl (init := 0) fun acc lk =>
        if isCallPullLookup c lk then acc + 1 else acc
      max callPulls 1

/-- True iff `nodes[idx]` is a negated multiplicity expression: either `Node.neg _`
(Rust `Lookup::pull`) or `Node.sub z _` where `nodes[z] = Node.const 0` (Lean `WideStage` /
`VectorRom` `0 - mult`). -/
def isNegatedMultiplicity (nodes : Array (Node Goldilocks)) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | some (Node.neg _) => true
  | some (Node.sub z _) =>
    match nodes[z]? with
    | some (Node.const c) => c.val.toNat == 0
    | _ => false
  | _ => false

/-- True iff `lk` is a `ROM = 2` receive pull: negated multiplicity (`Node.neg _` or
`Node.sub (Node.const 0) _`), `args.size ≥ 3`, `args[0] = Const ROM_CHANNEL`,
`args[1] = Const w`, and `w + 3 = args.size`. -/
def isRomPullLookup (c : KeyCircuit) (lk : Lookup) : Bool :=
  if !isNegatedMultiplicity c.graph.nodes lk.multiplicity then false
  else if lk.args.size < 3 then false
  else
    match lk.args[0]?, lk.args[1]? with
    | some a0, some a1 =>
      match c.graph.nodes[a0]?, c.graph.nodes[a1]? with
      | some (Node.const ch), some (Node.const wVal) =>
        ch.val.toNat == ROM_CHANNEL && wVal.val.toNat + 3 == lk.args.size
      | _, _ => false
    | _, _ => false

/-- Bottom-up `O(nodes.size)` pass computing, for each node index `i`, whether the DAG rooted at
`nodes[i]` transitively references any `Main` column (`col.source == .main`). -/
def nodesRefMain (nodes : Array (Node Goldilocks)) : Array Bool := Id.run do
  let mut refs : Array Bool := Array.mkEmpty nodes.size
  for node in nodes do
    let r := match node with
      | .var col => col.source == .main
      | .add a b | .sub a b | .mul a b => refs.getD a false || refs.getD b false
      | .neg a => refs.getD a false
      | _ => false
    refs := refs.push r
  return refs

/-- True iff `c` has `preprocessedHeight > 0` and at least one lookup whose `args` transitively
reference a `Main` column (witness-valued fixed-address ROM / periodic circuit such as
`WideStage.romCircuit`, `VectorRom`, `Periodic.Compact`, `Periodic.narrowCircuit`, or
`SingleCircuit.pack`). Read-only fixed map tables reference `Main` only in `multiplicity` and only
`Const`/`Preprocessed` in `args`, so they return `false`. -/
def circuitHasPrepMainArgLookup (c : KeyCircuit) : Bool :=
  if c.preprocessedHeight == 0 || c.graph.lookups.isEmpty then false
  else
    let refs := nodesRefMain c.graph.nodes
    c.graph.lookups.any fun lk => lk.args.any fun a => refs.getD a false

/-- True iff `c` is an unsegmented ROM / witness-valued fixed-address circuit (sound only for
1 shard): no `MEMSEG = 16` boundary lookup, and EITHER an explicit `ROM = 2` receive pull OR
`preprocessedHeight > 0` with a lookup whose `args` transitively reference a `Main` column. -/
def circuitHasUnsegmentedRomPull (c : KeyCircuit) : Bool :=
  (circuitMemsegWidth? c).isNone &&
    (c.graph.lookups.any (isRomPullLookup c) || circuitHasPrepMainArgLookup c)

/-- True iff any circuit in `k` is an unsegmented `<ROM:w>` circuit (which lacks `MEMSEG = 16`
cross-shard address uniqueness and is therefore sound ONLY for single-shard batches). -/
def keyHasUnsegmentedRom (k : Key) : Bool :=
  k.circuits.any circuitHasUnsegmentedRomPull

/-- Collect all distinct `MEMSEG = 16` ROM payload widths declared by `k.circuits`. -/
def romWidthsOfKey (k : Key) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for c in k.circuits do
    if let some w := circuitMemsegWidth? c then
      if !out.contains w then
        out := out.push w
  return out

/-- Validate `MEMSEG = 16` closure pairs on batch messages. -/
def checkClosurePairs (messages : Array (BatchMessage Goldilocks)) : Bool :=
  if messages.size % 2 != 0 || messages.size > 2 * MAX_CLOSURE_PAIRS then false
  else
    let numPairs := messages.size / 2
    Id.run do
      let mut prevW : Nat := 0
      let mut prevB : Nat := 0
      let mut hasPrev := false
      for i in [0:numPairs] do
        let some pull := messages[2 * i]? | return false
        let some push := messages[2 * i + 1]? | return false
        if pull.multiplicity.add Goldilocks.one != Goldilocks.zero then return false
        if push.multiplicity != Goldilocks.one then return false
        if pull.args.size != 3 || push.args.size != 3 then return false
        let some pullCh := pull.args[0]? | return false
        let some pushCh := push.args[0]? | return false
        if pullCh.val.toNat != MEMSEG_CHANNEL || pushCh.val.toNat != MEMSEG_CHANNEL then
          return false
        let some pullW := pull.args[1]? | return false
        let some pushW := push.args[1]? | return false
        let w := pullW.val.toNat
        if pushW.val.toNat != w then return false
        let some pullA := pull.args[2]? | return false
        let some pushB := push.args[2]? | return false
        let a := pullA.val.toNat
        let b := pushB.val.toNat
        if a ≥ b then return false
        if hasPrev then
          if w < prevW then return false
          if w == prevW && a < prevB then return false
        prevW := w
        prevB := b
        hasPrev := true
      return true

/-- Check whether `p` satisfies the Release 0.5 security floor:
- For binary inner `v6` (`maxLogArity = 1`, `logFinalPolyLen = 0`): `Aiur.meetsSecurityFloor`
  and the proved inner preset `Aiur.meetsInnerProvedPreset` (`logBlowup = 2`, `numQueries ≥ 128`,
  `queryPowBits = 20`).
- For multi-arity 8-ary EP1 (`maxLogArity = 3`, `logFinalPolyLen = 8`, `logBlowup = 4`): exactly
  one of the three shipped transparent profiles (`Aiur.meetsEp1ProvedPreset`): balanced
  `(numQueries = 58, queryPowBits = 28)`, fast `(62, 24)` or compact `(55, 30)`, commit proof of
  work `0`. (Before the floors were tightened to the proved presets this branch admitted any
  `numQueries ≥ 58` with `queryPowBits ≥ 28`, and so on, which no theorem covers.) -/
def checkParamsFloor (p : KeyParams) (allowBelowFloor : Bool := false) : Bool :=
  if !p.stage1Pinning || p.capHeight != 0 || p.logBlowup < 1 || p.numQueries < 1 then
    false
  else if allowBelowFloor then
    true
  else if p.maxLogArity == 1 && p.logFinalPolyLen == 0 then
    Aiur.meetsSecurityFloor
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ &&
    Aiur.meetsInnerProvedPreset
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
  else if p.maxLogArity == 3 && p.logFinalPolyLen == 8 && p.logBlowup == 4 then
    -- Exactly one of the three shipped Endpoint 1 profiles (the proved presets).
    Aiur.meetsEp1ProvedPreset
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
  else
    false

/-- Strict zero-PoW witness admissibility matching `multi-stark`: whenever `commitPowBits == 0`,
every commit PoW witness must be `0`, and whenever `queryPowBits == 0`, `queryPowWitness` must be `0`. -/
def powWitnessesAdmissible (p : KeyParams) (pb : PinnedBatch) : Bool :=
  pb.batch.proofs.all fun sp =>
    (p.commitPowBits != 0 || sp.openingProof.commitPowWitnesses.all (· == Goldilocks.zero)) &&
    (p.queryPowBits != 0 || sp.openingProof.queryPowWitness == Goldilocks.zero)

/-- Enforce `validate_preamble` policy on `(key, pb)`: shard count, per-circuit lookup bound,
`MEMSEG = 16` closure pairs & ROM widths, `K`-lane weighted batch row bound `≤ 2^39`, and
strict zero-PoW witness admissibility. -/
def validateIxPreamble (key : Key) (pb : PinnedBatch) (allowBelowFloor : Bool := false) : Bool :=
  let headers := pb.batch.preamble.headers
  let messages := pb.batch.preamble.messages
  if !checkParamsFloor key.params allowBelowFloor then false
  else if !key.circuits.all (fun c => decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS)) then false
  else if headers.size == 0 || headers.size > MAX_BATCH_SHARDS then false
  else if keyHasUnsegmentedRom key && headers.size != 1 then false
  else if pb.batch.proofs.size != headers.size then false
  else if !checkClosurePairs messages then false
  else if !powWitnessesAdmissible key.params pb then false
  else Id.run do
    let romWidths := romWidthsOfKey key
    let numPairs := messages.size / 2
    if numPairs > headers.size * romWidths.size then return false
    for i in [0:numPairs] do
      let some pull := messages[2 * i]? | return false
      let some wVal := pull.args[1]? | return false
      if !romWidths.contains wVal.val.toNat then return false
    let mut totalRows : Nat := 0
    for h in headers do
      if h.active.size != key.circuits.size then return false
      let mut degPos : Nat := 0
      for ci in [0:key.circuits.size] do
        let some act := h.active[ci]? | return false
        let some c := key.circuits[ci]? | return false
        if act then
          let some ld := h.logDegrees[degPos]? | return false
          degPos := degPos + 1
          if ld + key.params.logBlowup > 32 then return false
          totalRows := totalRows + (1 <<< ld) * circuitRowWeightFull c
          if totalRows > MAX_BATCH_ROWS then return false
      if degPos != h.logDegrees.size then return false
    return true

/-- Tier-2 tensor challenge cap (`kCol + kOpen ≤ 32`) for a pinned shard proof (with 3-point
openings on main and active preprocessed traces). -/
def shardTensorChallengeCapOkPinned (key : Key) (sp : CertiFri.P3.Wire.ShardProof) : Bool :=
  match key.toPinnedSystem with
  | none => false
  | some sys =>
    let active := activeIndices sp.active
    let s1 := active.zipIdx.map fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      { logDegree := sp.logDegrees.getD pos 0, width := c.mainWidth, numPoints := 3 }
    let s2 := active.zipIdx.map fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      { logDegree := sp.logDegrees.getD pos 0, width := c.stage2Width, numPoints := 2 }
    let q := active.zipIdx.map fun (ci, pos) =>
      let c := sys.circuits.getD ci default
      { logDegree := sp.logDegrees.getD pos 0, width := 3 * c.quotientDegree, numPoints := 1 }
    let base : Fri.ClaimShape := [s1, s2, q]
    let shape := match sys.preprocessedCommit with
      | none => base
      | some _ =>
        let prep := (List.range sys.circuits.size).filterMap fun ci =>
          if (sys.preprocessedIndices.getD ci none).isNone then none
          else
            let c := sys.circuits.getD ci default
            match active.idxOf? ci with
            | some pos =>
              some { logDegree := sp.logDegrees.getD pos 0, width := c.preprocessedWidth, numPoints := 3 }
            | none =>
              some { logDegree := Nat.log2 c.preprocessedHeight, width := c.preprocessedWidth, numPoints := 1 }
        base ++ [prep]
    let kCol := Fri.tensorNumChallenges (Fri.maxWidth shape)
    let kOpen := Fri.tensorNumChallenges (Fri.maxOpeningsPerHeight sys.fri.logBlowup shape)
    decide (kCol + kOpen ≤ 32)

/-- Build the `CertiFri.Stark.Profile` corresponding to a decoded pinned `Key`. -/
def runtimeProfile (key : Key) (allowInactivePrep : Bool := false) : Profile where
  fri := key.params.toFriParams
  bounds := {
    shards := MAX_BATCH_SHARDS
    claims := MAX_SHARD_CLAIMS
    messages := 2 * MAX_CLOSURE_PAIRS
    len := MAX_ITEM_LEN
    rows := MAX_BATCH_ROWS
    lookupRows := MAX_BATCH_ROWS * MAX_CIRCUIT_LOOKUPS
  }
  listSize := 1
  zk := false
  rejectInactivePreprocessed := !allowInactivePrep
  stage1Pinning := true
  statementChecks := false

/-- **End-to-end pure-Lean pinned Protocol `v6` byte verifier** built directly on
`CertiFri.Stark.Profile.verifyBytesPinned` plus Ix's `validate_preamble` policy on
`CertiFri.P3.Wire.pinnedBatchMessagesOf`. Supports both inner binary `v6` and multi-arity
8-ary EP1 proofs with zero Mathlib and zero Rust FFI. -/
def verifyBytesPinnedIx (vkBytes claimsBytes proofBytes : ByteArray)
    (allowBelowFloor : Bool := false) (allowInactivePrep : Bool := false) : Bool :=
  match decodeKey vkBytes, decodeBatchPinned proofBytes, pinnedBatchMessagesOf proofBytes with
  | some key, some pb, some msgs =>
    if !validateIxPreamble key pb allowBelowFloor then false
    else if !pb.batch.proofs.all (shardTensorChallengeCapOkPinned key) then false
    else
      let profile := runtimeProfile key allowInactivePrep
      let messagesBytes := encodeMessages msgs
      profile.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes
  | _, _, _ => false

/-- Production byte-level pinned Protocol `v6` verifier (strictly enforcing the Release 0.5
security floor, `stage_1_pinning = 1`, active preprocessed circuits, `MEMSEG = 16` closure pairs,
`K`-lane `2^39` weighted row bound, and `CertiFri.Stark.Profile.verifyBytesPinned`). -/
def verifyBytesPinnedProduction (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBytesPinnedIx vkBytes claimsBytes proofBytes false false

/-! ## Regression Controls: Unsegmented `<ROM:w>` Multi-Shard Rejection (Finding 11 / Alpha-8) -/

section RegressionControls

private def mkTestConst (n : Nat) : Node Goldilocks :=
  Node.const (Goldilocks.ofNat n)

private def mkTestMainVar (col : Nat) : Node Goldilocks :=
  Node.var ⟨.main, false, col⟩

private def mkTestPrepVar (col : Nat) : Node Goldilocks :=
  Node.var ⟨.preprocessed, false, col⟩

/-- Synthetic Rust-style unsegmented `<ROM:1>` circuit (`preprocessedHeight = 0`, `Node.neg _`). -/
private def testRustUnsegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,     -- 0: Const 2
          mkTestConst 1,               -- 1: Const 1 (w = 1)
          mkTestMainVar 0,             -- 2: addr
          mkTestMainVar 1,             -- 3: payload
          mkTestMainVar 2,             -- 4: count
          Node.neg 4                   -- 5: -count
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] } }

/-- Synthetic Lean `WideStage`-style unsegmented `<ROM:1>` circuit (`preprocessedHeight = 16`,
`Node.sub (Node.const 0) (Node.var 0)`). -/
private def testWideStageUnsegRom1 : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,               -- 0: Const 0
          mkTestMainVar 0,             -- 1: mult
          Node.sub 0 1,                -- 2: 0 - mult
          mkTestConst ROM_CHANNEL,     -- 3: Const 2
          mkTestConst 1,               -- 4: Const 1 (w = 1)
          mkTestPrepVar 0,             -- 5: preprocessed addr
          mkTestMainVar 1              -- 6: word_0
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] } }

/-- Synthetic segmented `MEMSEG = 16` `<ROM:1>` circuit. -/
private def testSegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,     -- 0: Const 2
          mkTestConst 1,               -- 1: Const 1 (w = 1)
          mkTestMainVar 0,             -- 2: addr
          mkTestMainVar 1,             -- 3: payload
          mkTestMainVar 2,             -- 4: count
          Node.neg 4,                  -- 5: -count
          mkTestConst MEMSEG_CHANNEL,  -- 6: Const 16
          mkTestMainVar 3              -- 7: active
        ]
        zeros := #[]
        lookups := #[
          { multiplicity := 5, args := #[0, 1, 2, 3] },
          { multiplicity := 7, args := #[6, 1, 2] }
        ] } }

private def mkTestKey (c : KeyCircuit) : Key :=
  { vkDigest := default
    params :=
      { logBlowup := 2
        capHeight := 0
        logFinalPolyLen := 0
        maxLogArity := 1
        numQueries := 128
        commitPowBits := 0
        queryPowBits := 20
        stage1Pinning := true }
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

private def mkTestPinnedBatch (numShards : Nat) : PinnedBatch :=
  let hdr : CertiFri.Stark.ShardHeader Goldilocks Digest :=
    { active := #[true]
      stage1Commit := default
      logDegrees := #[4]
      claims := #[] }
  let sp : CertiFri.P3.Wire.ShardProof :=
    ⟨#[true], default, default, default, #[], #[4], #[], #[], #[], #[],
      { commitPhaseCommits := #[]
        commitPowWitnesses := #[]
        inputOpenings := #[]
        commitPhaseOpenings := #[]
        finalPoly := #[]
        queryPowWitness := Goldilocks.zero }⟩
  { batch :=
      { preamble :=
          { headers := Array.replicate numShards hdr
            messages := #[] }
        proofs := Array.replicate numShards sp }
    pinned := #[] }

-- Positive & negative detection controls
#guard circuitHasUnsegmentedRomPull testRustUnsegRom1 == true
#guard circuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true
#guard circuitHasUnsegmentedRomPull testSegRom1 == false

-- Unsegmented Rust-style <ROM:1>: 2 shards REJECTED, 1 shard ACCEPTED
#guard validateIxPreamble (mkTestKey testRustUnsegRom1) (mkTestPinnedBatch 2) true == false
#guard validateIxPreamble (mkTestKey testRustUnsegRom1) (mkTestPinnedBatch 1) true == true

-- Unsegmented WideStage-style <ROM:1> (preprocessedHeight > 0, 0 - mult): 2 shards REJECTED, 1 shard ACCEPTED
#guard validateIxPreamble (mkTestKey testWideStageUnsegRom1) (mkTestPinnedBatch 2) true == false
#guard validateIxPreamble (mkTestKey testWideStageUnsegRom1) (mkTestPinnedBatch 1) true == true

-- Segmented MEMSEG = 16 <ROM:1>: 2 shards ACCEPTED
#guard validateIxPreamble (mkTestKey testSegRom1) (mkTestPinnedBatch 2) true == true

-- Finding 17B: `Periodic.Compact`-style (`preprocessedHeight > 0`, `args = [Var Prep 2, Var Prep 3, Var Main 1]`)
-- is flagged & rejected at 2 shards / accepted at 1 shard; read-only fixed table is NOT flagged.
private def testPeriodicCompactCircuit : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestPrepVar 0, -- selL
          mkTestPrepVar 2, -- bus_code
          mkTestPrepVar 3, -- addr
          mkTestMainVar 0, -- count
          mkTestMainVar 1, -- val_0
          Node.mul 1 4,    -- selL * count
          Node.sub 0 6     -- 0 - selL * count
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] } }

private def testReadOnlyFixedTableCircuit : KeyCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 3,   -- fixed-table channel tag
          mkTestPrepVar 0, -- fixed col 0
          mkTestPrepVar 1, -- fixed col 1
          mkTestMainVar 0, -- multiplicity count
          Node.neg 3       -- -count
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] } }

#guard circuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true
#guard validateIxPreamble (mkTestKey testPeriodicCompactCircuit) (mkTestPinnedBatch 2) true == false
#guard validateIxPreamble (mkTestKey testPeriodicCompactCircuit) (mkTestPinnedBatch 1) true == true

#guard circuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false
#guard validateIxPreamble (mkTestKey testReadOnlyFixedTableCircuit) (mkTestPinnedBatch 2) true == true

end RegressionControls

end Ix.Cert.MultiStark.PinnedVerifier

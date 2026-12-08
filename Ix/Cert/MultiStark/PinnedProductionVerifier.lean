import CertiFriP3.VerifyBytes
import CertiFri.Stark.ConstraintsPlain
import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.PinnedVerifier

/-! # Pure-Lean Pinned Protocol `v6` Multi-STARK Verifier (`Ix.Cert.MultiStark.PinnedVerifier`)

Module `Ix.Cert.MultiStark.PinnedProductionVerifier`. Its declarations keep the namespace
`Ix.Cert.MultiStark.PinnedVerifier`; the module `Ix.Cert.MultiStark.PinnedVerifier` is a
different verifier (namespace `Ix.Cert.MultiStark.Pinned`, the `ix verify` default,
`Pinned.verifyBatchBytesPinned`). This one runs CertiFRI's `Profile.verifyBytesPinned` under
the key-derived `runtimeProfile key` (matching `Pinned.aiurProfile` for inner binary `v6` at
`L = 5` and exact CertiFRI preset `L ∈ {8, 10}` for pinned Endpoint 1). `statementChecks` is
`false` (matching `Pinned.aiurProfile` for field-balance / plain-constraint theorems; integer-balance
theorems in `VerifyBytesPinnedMultiKeyed` / `SecurityAudit` additionally require
`Model.balanceKeyOk` and `statementChecks = true`).

Mathlib-free, zero-FFI byte-level verifier for **Release 0.5 pinned Protocol `v6`**
(`Goldilocks^3`, 32-byte `BLAKE3-256`, `FriBatching::Tensor`, `stage_1_pinning = 1`) batch proofs,
built directly on `CertiFri.Stark.Profile.verifyBytesPinned` (`CertiFriP3/VerifyBytes.lean`) and
supporting both:
- **Inner binary `v6`** (`maxLogArity = 1`, `logFinalPolyLen = 0`, `L = 5`: IxVM, recursion,
  aggregation), and
- **Pinned multi-arity 8-ary EP1** (`maxLogArity = 3`, `logFinalPolyLen = 8`, `logBlowup = 4`:
  ONLY `compact400KBBalanced` at `L = 8` and `ultraCompact400KBZk` at `L = 10`, matching
  `CertiFri.Stark.Preset.pinned` and `stark_key::security::EP1_PINNED_PRESETS`; explicitly
  rejecting pinned `compact400KBFast`).

Enforces full fail-closed key admission (`keyAdmissionOkRuntime`) and Ix's application-level
preamble policy (`validateIxPreamble`) on the decoded verifying key and batch messages
(`CertiFri.P3.Wire.pinnedBatchMessagesOf`):
1. `stage_1_pinning == true` and `cap_height == 0`.
2. Parameter security floor & proved pinned preset: `Aiur.meetsSecurityFloor &&
   Aiur.meetsInnerProvedPreset` (`L = 5`) for inner binary `v6`, or
   `Aiur.meetsEp1SecurityFloor && Aiur.meetsEp1PinnedProvedPreset` (`balanced` `L = 8` /
   `compact`/`ultraZk` `L = 10`, rejecting `ep1Fast`) for multi-arity keys.
3. Full CertiFRI key admission (`keyAdmissionOkRuntime`): `key.wireOk`, `key.toPinnedSystem`,
   `System.admissible` (`fixedOk && heightOk && lookupsPlainOk`), `Admissible.pinningOk` at exact
   preset `L ∈ {5, 8, 10}` and key-derived `runtimeBoundsOf` (`shards = 2^16`, `claims = 1`,
   `messages = 2^17`, `len = max 3 (maxLookupLen key)`, `rows = ⌊roundBudget / C(L,2)⌋`,
   `lookupRows = lookupRowsBudget`), `Admissible.mainWidthOk`, and `Admissible.constraintsPlainOk`.
4. `1 ≤ headers.size ≤ 2^16` (`MAX_BATCH_SHARDS`), per-circuit `lookups.size < 2^24`
   (`MAX_CIRCUIT_LOOKUPS`), `Admissible.rowBudgetOk` against key-derived `rows` and `lookupRows`,
   and strict zero-PoW witness admissibility (`powWitnessesAdmissible`).
5. `MEMSEG = 16` closure-pair validation (`checkClosurePairs`: paired `(-1, [16, w, a])`,
   `(+1, [16, w, b])` with strict `a < b < p`, ascending non-overlapping intervals, declared ROM
   widths, and `numPairs ≤ shards * romWidths.size`).
6. Exact Rust-parity `K`-lane logical row-weight accounting (`validateIxPreamble`:
   `Σ (2^ld * weight(c)) ≤ 2^39` across `CALL`-pull vectorized chips and segmented/unsegmented
   `<ROM:w>` circuits, plus single-shard enforcement for unsegmented ROM).
7. Exact `CertiFri.Stark.Profile.verifyBytesPinned` verification under key-derived `runtimeProfile`
   (including active-preprocessed circuit enforcement when `allowInactivePrep = false`, Tier-2
   tensor challenge cap `kCol + kOpen ≤ 32`, and exact claim + message binding).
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

/-- Maximum claims per shard admitted in the runtime profile bounds (`Pinned.MAX_SHARD_CLAIMS`). -/
def MAX_SHARD_CLAIMS : Nat := Ix.Cert.MultiStark.Pinned.MAX_SHARD_CLAIMS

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
def checkClosurePairs (messages : Array (CertiFri.Stark.BatchMessage Goldilocks)) : Bool :=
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

/-- Check whether `p` satisfies the Release 0.5 **pinned** security floor:
- For binary inner `v6` (`maxLogArity = 1`, `logFinalPolyLen = 0`): `Aiur.meetsSecurityFloor`
  and the proved inner preset `Aiur.meetsInnerProvedPreset` (`logBlowup = 2`, `numQueries ≥ 128`,
  `queryPowBits = 20`, `L = 5`).
- For multi-arity 8-ary EP1 (`maxLogArity = 3`, `logFinalPolyLen = 8`, `logBlowup = 4`): ONLY the
  two CertiFRI-proved **pinned** Endpoint 1 profiles (`Aiur.meetsEp1PinnedProvedPreset`): `balanced`
  `(numQueries = 58, queryPowBits = 28, L = 8)` or `compact`/`ultraZk` `(55, 30, L = 10)`, commit
  proof of work `0`. Explicitly rejects pinned `ep1Fast` `(62, 24)` (`Preset.pinned .fast = false`),
  even when `allowBelowFloor = true`. -/
def checkParamsFloor (p : KeyParams) (allowBelowFloor : Bool := false) : Bool :=
  if !p.stage1Pinning || p.capHeight != 0 || p.logBlowup < 1 || p.numQueries < 1 then
    false
  else if allowBelowFloor then
    if p.logBlowup == 4 || p.maxLogArity != 1 || p.logFinalPolyLen != 0 then
      Aiur.meetsEp1SecurityFloor
        ⟨p.logBlowup, p.capHeight⟩
        ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ &&
      Aiur.meetsEp1PinnedProvedPreset
        ⟨p.logBlowup, p.capHeight⟩
        ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
    else
      true
  else if p.maxLogArity == 1 && p.logFinalPolyLen == 0 then
    Aiur.meetsSecurityFloor
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ &&
    Aiur.meetsInnerProvedPreset
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
  else if p.maxLogArity == 3 && p.logFinalPolyLen == 8 && p.logBlowup == 4 then
    Aiur.meetsEp1SecurityFloor
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ &&
    Aiur.meetsEp1PinnedProvedPreset
      ⟨p.logBlowup, p.capHeight⟩
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
  else
    false

/-- Exact CertiFRI Johnson list bound `L ∈ {5, 8, 10}` for a pinned key's parameters, matching
`Aiur.pinnedListSize?` and Rust `stark_key::admission::list_size_for_params(..., true)`:
- inner binary proved preset → `some 5` (`C(5,2) = 10`);
- Endpoint 1 `balanced` `(4, 8, 3, 58, 0, 28)` → `some 8` (`C(8,2) = 28`);
- Endpoint 1 `compact`/`ultraZk` `(4, 8, 3, 55, 0, 30)` → `some 10` (`C(10,2) = 45`);
- pinned `ep1Fast` or unrecognized `lb = 4` / multi-arity tuples → `none` (fail closed);
- below-floor binary test fixtures (`allowBelowFloor = true`, `lb ≠ 4`, `mla = 1`, `lfp = 0`) → `some 5`. -/
def runtimeListSize? (p : KeyParams) (allowBelowFloor : Bool := false) : Option Nat :=
  let c : Aiur.CommitmentParameters := ⟨p.logBlowup, p.capHeight⟩
  let f : Aiur.FriParameters :=
    ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
  match Aiur.pinnedListSize? c f with
  | some l => some l
  | none =>
    if allowBelowFloor && p.logBlowup != 4 && p.maxLogArity == 1 && p.logFinalPolyLen == 0 then
      some 5
    else
      none

/-- Row budget `⌊roundBudget / C(L, 2)⌋` for Johnson list size `L ≥ 2` (`0` if `L < 2`). -/
def rowsBudgetFor (listSize : Nat) : Nat :=
  if listSize < 2 then 0
  else
    let pairs := listSize * (listSize - 1) / 2
    Ix.Cert.MultiStark.Pinned.roundBudget / pairs

/-- Key-derived `BatchBounds` for a pinned key with pinned system `sys` at exact preset Johnson
list size `listSize`: `shards = 2^16`, `claims = 1`, `messages = 2^17`,
`len = max 3 (Pinned.maxLookupLen key)`, `rows = rowsBudgetFor listSize`, and
`lookupRows = Pinned.lookupRowsBudget sys (Pinned.aiurSizeBounds key)`. -/
def runtimeBoundsOf (key : Key) (sys : System Goldilocks Digest) (listSize : Nat) : BatchBounds :=
  let base := Ix.Cert.MultiStark.Pinned.aiurSizeBounds key
  { base with
    rows := rowsBudgetFor listSize
    lookupRows := Ix.Cert.MultiStark.Pinned.lookupRowsBudget sys base }

/-- Key-derived `BatchBounds` for `key` under `allowBelowFloor` (`rows = 0, lookupRows = 0`
fail-closed whenever `key` has no admitted pinned list size or pinned system). -/
def runtimeBounds (key : Key) (allowBelowFloor : Bool := false) : BatchBounds :=
  match runtimeListSize? key.params allowBelowFloor, Ix.Cert.MultiStark.Pinned.pinnedBuild key with
  | some listSize, some sys => runtimeBoundsOf key sys listSize
  | _, _ => Ix.Cert.MultiStark.Pinned.aiurSizeBounds key

/-- Build the key-derived `CertiFri.Stark.Profile` corresponding to a decoded pinned `Key`.
For inner binary `v6` keys (`L = 5`) this matches `Pinned.aiurProfile key` field-for-field
(except `rejectInactivePreprocessed := !allowInactivePrep`); for pinned Endpoint 1 keys it
uses exact preset `L = 8` (`balanced`) or `L = 10` (`ultraZk`) with `rowsBudgetFor L` and
`Pinned.lookupRowsBudget`. Unadmitted keys (e.g. pinned `ep1Fast`) fail closed with `listSize = 0`
and zero row budgets. -/
def runtimeProfile (key : Key) (allowInactivePrep : Bool := false)
    (allowBelowFloor : Bool := false) : Profile :=
  let listSize := (runtimeListSize? key.params allowBelowFloor).getD 0
  { fri := key.params.toFriParams
    bounds := runtimeBounds key allowBelowFloor
    listSize := listSize
    zk := false
    rejectInactivePreprocessed := !allowInactivePrep
    stage1Pinning := true
    statementChecks := false }

/-- Full fail-closed key admission for `PinnedProductionVerifier`:
enforces `checkParamsFloor` (rejecting pinned `ep1Fast`), `key.wireOk`, preprocessed width/height
consistency, exact preset `listSize ∈ {5, 8, 10}`, `key.toPinnedSystem = some sys`,
`System.admissible` (`fixedOk && heightOk && lookupsPlainOk`), `Admissible.pinningOk` at exact
preset `L` and key-derived `runtimeBoundsOf`, `Admissible.mainWidthOk`, and
`Admissible.constraintsPlainOk`. -/
def keyAdmissionOkRuntime (key : Key) (allowBelowFloor : Bool := false) : Bool :=
  if !checkParamsFloor key.params allowBelowFloor then false
  else if !key.wireOk then false
  else if !key.circuits.all (fun c => c.preprocessedHeight == 0 || 0 < c.preprocessedWidth) then false
  else
    match runtimeListSize? key.params allowBelowFloor, key.toPinnedSystem with
    | some listSize, some sys =>
      let bounds := runtimeBoundsOf key sys listSize
      sys.admissible &&
        Admissible.pinningOk Goldilocks.order 3 listSize bounds sys &&
        Admissible.mainWidthOk sys &&
        Admissible.constraintsPlainOk sys
    | _, _ => false

/-- Every key accepted by `keyAdmissionOkRuntime` has a `runtimeProfile` whose derived `listSize`
and `bounds` satisfy `System.admissible`, `CertiFri.Stark.Admissible.pinningOk`,
`Admissible.mainWidthOk`, and `Admissible.constraintsPlainOk`. -/
theorem keyAdmissionOkRuntime_pinningOk {key : Key} {allowInactivePrep allowBelowFloor : Bool}
    (h : keyAdmissionOkRuntime key allowBelowFloor = true) :
    ∃ sys, key.toPinnedSystem = some sys ∧
      sys.admissible = true ∧
      Admissible.pinningOk Goldilocks.order 3
        (runtimeProfile key allowInactivePrep allowBelowFloor).listSize
        (runtimeProfile key allowInactivePrep allowBelowFloor).bounds sys = true ∧
      Admissible.mainWidthOk sys = true ∧
      Admissible.constraintsPlainOk sys = true := by
  unfold keyAdmissionOkRuntime at h
  by_cases hfl : checkParamsFloor key.params allowBelowFloor = true
  · simp only [hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hwire : key.wireOk = true
    · simp only [hwire, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpw : key.circuits.all (fun c => c.preprocessedHeight == 0 || 0 < c.preprocessedWidth) = true
      · simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hls : runtimeListSize? key.params allowBelowFloor with
        | none => simp [hls] at h
        | some listSize =>
          cases hsys : key.toPinnedSystem with
          | none => simp [hls, hsys] at h
          | some sys =>
            simp only [hls, hsys, Bool.and_eq_true] at h
            have hpin : key.params.stage1Pinning = true := by
              unfold Key.toPinnedSystem at hsys
              cases hp : key.params.stage1Pinning
              · simp [hp] at hsys
              · rfl
            have hbuild : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some sys := by
              simpa [Key.toPinnedSystem, hpin] using hsys
            refine ⟨sys, rfl, h.1.1.1, ?_, h.1.2, h.2⟩
            simpa [runtimeProfile, runtimeBounds, hls, hbuild] using h.1.1.2
      · have hpwf : key.circuits.all (fun c => c.preprocessedHeight == 0 || 0 < c.preprocessedWidth) = false :=
          Bool.eq_false_iff.mpr hpw
        simp [hpwf] at h
    · have hwiref : key.wireOk = false := Bool.eq_false_iff.mpr hwire
      simp [hwiref] at h
  · have hflf : checkParamsFloor key.params allowBelowFloor = false := Bool.eq_false_iff.mpr hfl
    simp [hflf] at h

/-- Strict zero-PoW witness admissibility matching `multi-stark`: whenever `commitPowBits == 0`,
every commit PoW witness must be `0`, and whenever `queryPowBits == 0`, `queryPowWitness` must be `0`. -/
def powWitnessesAdmissible (p : KeyParams) (pb : PinnedBatch) : Bool :=
  pb.batch.proofs.all fun sp =>
    (p.commitPowBits != 0 || sp.openingProof.commitPowWitnesses.all (· == Goldilocks.zero)) &&
    (p.queryPowBits != 0 || sp.openingProof.queryPowWitness == Goldilocks.zero)

/-- Enforce key admission, key-derived `Admissible.rowBudgetOk`, and `validate_preamble` policy on
`(key, pb)`: shard count, per-circuit lookup bound, `MEMSEG = 16` closure pairs & ROM widths,
`K`-lane weighted batch row bound `≤ 2^39`, and strict zero-PoW witness admissibility. -/
def validateIxPreamble (key : Key) (pb : PinnedBatch) (allowBelowFloor : Bool := false) : Bool :=
  let headers := pb.batch.preamble.headers
  let messages := pb.batch.preamble.messages
  if !keyAdmissionOkRuntime key allowBelowFloor then false
  else if !key.circuits.all (fun c => decide (c.graph.lookups.size < MAX_CIRCUIT_LOOKUPS)) then false
  else if headers.size == 0 || headers.size > MAX_BATCH_SHARDS then false
  else if keyHasUnsegmentedRom key && headers.size != 1 then false
  else if pb.batch.proofs.size != headers.size then false
  else if !checkClosurePairs messages then false
  else if !powWitnessesAdmissible key.params pb then false
  else
    match key.toPinnedSystem with
    | none => false
    | some sys =>
      if !Admissible.rowBudgetOk sys (runtimeBounds key allowBelowFloor) pb.batch.preamble then false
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

/-- **End-to-end pure-Lean pinned Protocol `v6` byte verifier** built directly on
`CertiFri.Stark.Profile.verifyBytesPinned` with full fail-closed key admission
(`keyAdmissionOkRuntime`: `System.admissible`, `Admissible.pinningOk` at exact preset
`L ∈ {5, 8, 10}` and key-derived `runtimeBoundsOf`, `Admissible.mainWidthOk`,
`Admissible.constraintsPlainOk`, `Key.wireOk`) plus Ix's `validateIxPreamble` policy on
`CertiFri.P3.Wire.pinnedBatchMessagesOf`. Supports inner binary `v6` (`L = 5`) and pinned
multi-arity 8-ary EP1 (`balanced` `L = 8`, `compact`/`ultraZk` `L = 10`; rejects pinned
`ep1Fast`) with zero Mathlib and zero Rust FFI. -/
def verifyBytesPinnedIx (vkBytes claimsBytes proofBytes : ByteArray)
    (allowBelowFloor : Bool := false) (allowInactivePrep : Bool := false) : Bool :=
  match decodeKey vkBytes, decodeBatchPinned proofBytes, pinnedBatchMessagesOf proofBytes with
  | some key, some pb, some msgs =>
    if !keyAdmissionOkRuntime key allowBelowFloor then false
    else if !validateIxPreamble key pb allowBelowFloor then false
    else if !pb.batch.proofs.all (shardTensorChallengeCapOkPinned key) then false
    else
      let profile := runtimeProfile key allowInactivePrep allowBelowFloor
      let messagesBytes := encodeMessages msgs
      profile.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes
  | _, _, _ => false

/-- Production byte-level pinned Protocol `v6` verifier (strictly enforcing the Release 0.5
pinned preset floor, `stage_1_pinning = 1`, `keyAdmissionOkRuntime` at exact `L ∈ {5, 8, 10}`,
active preprocessed circuits, `MEMSEG = 16` closure pairs, `K`-lane `2^39` weighted row bound,
key-derived `Admissible.rowBudgetOk`, and `CertiFri.Stark.Profile.verifyBytesPinned`). -/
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

private def mkTestKeyWithParams (p : KeyParams) (c : KeyCircuit) : Key :=
  let hasPrep := c.preprocessedHeight != 0
  { vkDigest := default
    params := p
    circuits := #[c]
    preprocessedCommit := if hasPrep then some #[default] else none
    preprocessedIndices := #[if hasPrep then some 0 else none] }

private def mkTestKey (c : KeyCircuit) : Key :=
  mkTestKeyWithParams
    { logBlowup := 2
      capHeight := 0
      logFinalPolyLen := 0
      maxLogArity := 1
      numQueries := 128
      commitPowBits := 0
      queryPowBits := 20
      stage1Pinning := true } c

private def mkTestPinnedBatch (numShards : Nat) (logDeg : Nat := 4) : PinnedBatch :=
  let hdr : CertiFri.Stark.ShardHeader Goldilocks Digest :=
    { active := #[true]
      stage1Commit := default
      logDegrees := #[logDeg]
      claims := #[] }
  let sp : CertiFri.P3.Wire.ShardProof :=
    ⟨#[true], default, default, default, #[], #[logDeg], #[], #[], #[], #[],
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

-- Wave 17 Finding 20 / 18A: exact preset list sizes (L ∈ {5, 8, 10}), pinned ep1Fast rejection,
-- key admission controls (`mainWidth=0`, `prepHeight=2^31`, `Stage2`-in-zeros, `zetaBound`),
-- `runtimeProfile` satisfying `Admissible.pinningOk`, and over-`lookupRowsBudget` batch rejection.
private def ep1BalancedParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 58, commitPowBits := 0, queryPowBits := 28, stage1Pinning := true }

private def ep1CompactParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 55, commitPowBits := 0, queryPowBits := 30, stage1Pinning := true }

private def ep1FastParams : KeyParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries := 62, commitPowBits := 0, queryPowBits := 24, stage1Pinning := true }

private def testSimpleCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph := { nodes := #[mkTestMainVar 0], zeros := #[], lookups := #[] } }

-- Exact preset L ∈ {5, 8, 10} and pinned ep1Fast rejection (even under allowBelowFloor = true)
#guard runtimeListSize? (mkTestKey testSimpleCircuit).params false == some 5
#guard runtimeListSize? ep1BalancedParams false == some 8
#guard runtimeListSize? ep1CompactParams false == some 10
#guard runtimeListSize? ep1FastParams false == none
#guard runtimeListSize? ep1FastParams true == none
#guard keyAdmissionOkRuntime (mkTestKey testSimpleCircuit) false == true
#guard keyAdmissionOkRuntime (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit) false == true
#guard keyAdmissionOkRuntime (mkTestKeyWithParams ep1CompactParams testSimpleCircuit) false == true
#guard keyAdmissionOkRuntime (mkTestKeyWithParams ep1FastParams testSimpleCircuit) false == false
#guard keyAdmissionOkRuntime (mkTestKeyWithParams ep1FastParams testSimpleCircuit) true == false

-- Derived `runtimeProfile` satisfies `Admissible.pinningOk` at exact L ∈ {5, 8, 10}
#guard (runtimeProfile (mkTestKey testSimpleCircuit)).listSize == 5
#guard (runtimeProfile (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit)).listSize == 8
#guard (runtimeProfile (mkTestKeyWithParams ep1CompactParams testSimpleCircuit)).listSize == 10
#guard match (mkTestKey testSimpleCircuit).toPinnedSystem with
  | some sys =>
    let p := runtimeProfile (mkTestKey testSimpleCircuit)
    Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
  | none => false
#guard match (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit).toPinnedSystem with
  | some sys =>
    let p := runtimeProfile (mkTestKeyWithParams ep1BalancedParams testSimpleCircuit)
    Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
  | none => false
#guard match (mkTestKeyWithParams ep1CompactParams testSimpleCircuit).toPinnedSystem with
  | some sys =>
    let p := runtimeProfile (mkTestKeyWithParams ep1CompactParams testSimpleCircuit)
    Admissible.pinningOk Goldilocks.order 3 p.listSize p.bounds sys
  | none => false

-- Key admission negative controls: mainWidth=0, prepHeight=2^31, Stage2-in-zeros, zetaBound>ROUND_BUDGET
#guard keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with mainWidth := 0 }) false == false
#guard keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
    preprocessedWidth := 1, preprocessedHeight := 2 ^ 31 }) false == false
#guard keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
    graph := { nodes := #[Node.var ⟨.stage2, false, 0⟩], zeros := #[0], lookups := #[] } }) false == false
#guard
  let zetaNodes : Array (Node Goldilocks) := Id.run do
    let mut ns : Array (Node Goldilocks) := #[mkTestMainVar 0]
    for i in [0:31] do
      ns := ns.push (Node.mul i i)
    return ns
  keyAdmissionOkRuntime (mkTestKey { testSimpleCircuit with
    lookupPrefixLen := 0,
    graph := { nodes := zetaNodes, zeros := #[], lookups := #[] } }) false == false

-- Exact Finding 20 (#227/#234) over-`lookupRowsBudget` bypass control:
-- 1 circuit with `lookups.size = 65535`, `maxLookupLen = 1024`, 512 shards at `logDegree = 30`:
-- `totalRows = 2^39 ≤ MAX_BATCH_ROWS` passes the weighted row cap, `keyAdmissionOkRuntime` passes,
-- yet `preambleRows (lookups.size) = 2^39 * 65535 = 3.603e16 > lookupRowsBudget = 6.755e15`
-- (`5.33×` over budget) is REJECTED by `validateIxPreamble` (and `Profile.verifyBytesPinned`)!
private def testOverLookupRowsCircuit : KeyCircuit :=
  let longLk : Lookup := { multiplicity := 0, args := Array.replicate 1024 0 }
  let shortLk : Lookup := { multiplicity := 0, args := #[0] }
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph := {
      nodes := #[mkTestMainVar 0]
      zeros := #[]
      lookups := #[longLk] ++ Array.replicate 65534 shortLk } }

#guard keyAdmissionOkRuntime (mkTestKey testOverLookupRowsCircuit) false == true
#guard validateIxPreamble (mkTestKey testOverLookupRowsCircuit) (mkTestPinnedBatch 512 30) false == false
#guard validateIxPreamble (mkTestKey testOverLookupRowsCircuit) (mkTestPinnedBatch 1 10) false == true

end RegressionControls

end Ix.Cert.MultiStark.PinnedVerifier

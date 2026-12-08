import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.Wire
import Ix.Aiur.Parameters

/-! # Multi-STARK Batch Preamble & Security-Envelope Validator (`Ix.Cert.MultiStark.Preamble`)

Enforces every semantic and cryptographic precondition required by
`Aiur.Audit.depth_grouped_activated_heap_sound_goldilocks_observed`,
`crates/stark-key/src/security.rs`, `crates/aiur/src/trace/stark/batch.rs`, and
`MultiStark/MultiStark/Modules/StarkVerifier.lean`:
1. Protocol parameters: `capHeight = 0`, `logFinalPolyLen = 0`, `maxLogArity = 1`, `1 ≤ logBlowup ≤ 4`,
   and the production Aiur query-phase security floor (`Aiur.meetsSecurityFloor`: per-`logBlowup`
   query floor, PoW ceiling `≤ 32`, `≥ 220` conjectured bits, `≥ 80` provable UD bits, `≥ 128`
   Johnson bits).
   (`checkParamsWithFloor ... true` is provided strictly as a test-harness waiver for toy fixtures.)
2. Shard count: `1 ≤ headers.size ≤ 2^16` (`MAX_BATCH_SHARDS`) and `proofs.size = headers.size`.
3. Per-circuit lookup bound: `circuit.lookups.size < 2^24` (`MAX_CIRCUIT_LOOKUPS`), and no
   inactive preprocessed/fixed-table circuits (`StarkVerifier.lean:470,484`, `batch.rs:283`).
4. Total batch row bound: `Σ_{s, active c} weight(c) * 2^{logDeg} ≤ 2^39` (`MAX_BATCH_ROWS`)
   and `logDeg ≤ maxLogDeg`.
5. `MEMSEG = 16` closure-pair validation (`assert_closure_pairs`, `StarkVerifier.lean:841-901`):
   messages pair into `(-1, [16, w, a])` followed by `(+1, [16, w, b])` with strict `a < b < p`
   in ascending `(w, [a, b))` order (guaranteeing disjoint half-open intervals and `I(p - 1) = 0`).
-/

namespace Ix.Cert.MultiStark

open CertiFri.P3

/-- Check fixed structural protocol parameter invariants enforced by `StarkVerifier.lean:909-911`
(without the cryptographic security floor; use `checkParams` for production). -/
def checkParamsStructural (p : StarkParams) : Bool :=
  p.capHeight == 0
    && p.logFinalPolyLen == 0
    && p.maxLogArity == 1
    && p.logBlowup ≥ 1
    && p.numQueries ≥ 1

/-- Check structural parameter invariants and (unless `allowBelowFloor = true` in test harnesses
for toy fixtures) the full production Aiur security floor (`Aiur.meetsSecurityFloor`) and proved
inner preset (`Aiur.meetsInnerProvedPreset`, matching `Pinned.keyFloorOk` and
`StarkKey.checkSecurityFloor`). -/
def checkParamsWithFloor (p : StarkParams) (allowBelowFloor : Bool := false) : Bool :=
  checkParamsStructural p
    && (allowBelowFloor
      || (Aiur.meetsSecurityFloor
            ⟨p.logBlowup, p.capHeight⟩
            ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
          && Aiur.meetsInnerProvedPreset
            ⟨p.logBlowup, p.capHeight⟩
            ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩))

/-- Production parameter check: enforces both structural protocol invariants and the full
Aiur security floor (`Aiur.meetsSecurityFloor`). -/
def checkParams (p : StarkParams) : Bool :=
  checkParamsWithFloor p false

/-- Check static system invariants: parameter checks (with optional test-harness floor waiver),
full structural verifying-key parity (`validateStarkSystemStructural`: canonical `vk_digest`,
preprocessed width/height & trailer consistency, `1 ≤ lookupGroupSize ≤ MAX_LOOKUP_GROUP`,
topological order & `u32` degree bounds, column/public bounds, `checkCompilerContexts` /
`checkLookupsPlain`, derived `maxConstraintDegree` & blowup budget, PoW ceiling `≤ 32`),
and lookup count `< 2^24`. -/
def checkSystemWithFloor (sys : StarkSystem) (allowBelowFloor : Bool := false) : Bool :=
  checkParamsWithFloor sys.params allowBelowFloor
    && (validateStarkSystemStructural sys).isOk
    && sys.circuits.all fun c => c.lookups.size < MAX_CIRCUIT_LOOKUPS

/-- Production static system check (enforcing the full Aiur security floor and all structural
verifying-key invariants). -/
def checkSystem (sys : StarkSystem) : Bool :=
  checkSystemWithFloor sys false

/-- Any system accepted by `checkSystemWithFloor` has a verified canonical `vk_digest` and every
circuit in it satisfies `Topological`, `checkLookupsPlain`, `LookupsPlain`, and the PCS blowup
degree budget. -/
theorem checkSystemWithFloor_sound {sys : StarkSystem} {allowBelowFloor : Bool}
    (h : checkSystemWithFloor sys allowBelowFloor = true) :
    sys.vkDigest = computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup := by
  unfold checkSystemWithFloor at h
  simp only [Bool.and_eq_true] at h
  have hv : (validateStarkSystemStructural sys).isOk = true := h.1.2
  cases hres : validateStarkSystemStructural sys with
  | error e => simp [hres, Except.isOk, Except.toBool] at hv
  | ok u => exact validateStarkSystemStructural_sound hres

/-- Production specialization of `checkSystemWithFloor_sound`. -/
theorem checkSystem_sound {sys : StarkSystem} (h : checkSystem sys = true) :
    sys.vkDigest = computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup :=
  checkSystemWithFloor_sound h

/-- `C6` vectorized ROM lane schedule (`crates/aiur/src/trace/stark/rom.rs`):
`8` lanes for `w ≤ 4`, `4` lanes for `5 ≤ w ≤ 12`, `1` lane otherwise. -/
def romLanes (w : Nat) : Nat :=
  if w ≤ 4 then 8
  else if w ≤ 12 then 4
  else 1

/-- If `c` carries a `MEMSEG = 16` lookup `[16, w, addr]` with constant tag and width,
return `some w`. Matches `crates/aiur/src/trace/stark/batch.rs:circuit_memseg_width` and
`StarkVerifier.lean:circuit_memseg_width`. -/
def circuitMemsegWidth? (c : SysCircuit) : Option Nat := Id.run do
  for lk in c.lookups do
    if lk.args.size == 3 then
      match lk.args[0]?, lk.args[1]? with
      | some tagId, some wId =>
        match c.nodes[tagId]?, c.nodes[wId]? with
        | some (GraphNode.const tagVal), some (GraphNode.const wVal) =>
          if tagVal.toNat == MEMSEG_CHANNEL then
            return some wVal.toNat
        | _, _ => pure ()
      | _, _ => pure ()
  return none

/-- Segmented-`<ROM:w>` lower-bound per-row weight retained for `FixedIxvmKey.circuitRowWeightKLane_bounds`.
`validatePreambleWithFloor` enforces the full Rust-parity `K`-lane weight `preambleCircuitRowWeight`. -/
def circuitRowWeight (c : SysCircuit) : Nat :=
  match circuitMemsegWidth? c with
  | some w =>
    let k := romLanes w
    if k > 1 && c.mainWidth == 1 + k * (w + 2) then k else 1
  | none => 1

private def preambleCallChannel : Nat := 1
private def preambleRomChannel : Nat := 2

/-- True iff `nodes[idx]` is a negated multiplicity expression: either `GraphNode.neg _`
(Rust `Lookup::pull`) or `GraphNode.sub z _` where `nodes[z] = GraphNode.const 0` (Lean
`WideStage` / `VectorRom` `0 - mult`). -/
def isSysNegatedMultiplicity (nodes : Array GraphNode) (idx : Nat) : Bool :=
  match nodes[idx]? with
  | some (GraphNode.neg _) => true
  | some (GraphNode.sub z _) =>
    match nodes[z]? with
    | some (GraphNode.const c) => c.toNat == 0
    | _ => false
  | _ => false

/-- True iff `lk` is a `ROM = 2` receive pull: negated multiplicity (`GraphNode.neg _` or
`GraphNode.sub (GraphNode.const 0) _`), `args.size ≥ 3`, `args[0] = Const 2`,
`args[1] = Const w`, and `w + 3 = args.size`. -/
def isSysRomPullLookup (c : SysCircuit) (lk : CompiledLookup) : Bool :=
  if !isSysNegatedMultiplicity c.nodes lk.multiplicity then false
  else if lk.args.size < 3 then false
  else
    match lk.args[0]?, lk.args[1]? with
    | some a0, some a1 =>
      match c.nodes[a0]?, c.nodes[a1]? with
      | some (GraphNode.const ch), some (GraphNode.const wVal) =>
        ch.toNat == preambleRomChannel && wVal.toNat + 3 == lk.args.size
      | _, _ => false
    | _, _ => false

/-- Extract the ROM payload width from a `<ROM:w>` `SysCircuit`, either segmented (`MEMSEG = 16`)
or unsegmented (`ROM = 2`). Exact parity with `PinnedVerifier.circuitRomWidthFull?` and
`crates/aiur/src/trace/stark/batch.rs:circuit_rom_width`. -/
def circuitRomWidth? (c : SysCircuit) : Option Nat :=
  match circuitMemsegWidth? c with
  | some w => some w
  | none =>
    if c.preprocessedHeight != 0 || c.lookups.isEmpty then none
    else Id.run do
      let mut romWidth : Option Nat := none
      for lk in c.lookups do
        match c.nodes[lk.multiplicity]? with
        | some (GraphNode.neg _) => pure ()
        | _ => return none
        if lk.args.size < 3 then return none
        let some a0 := lk.args[0]? | return none
        let some a1 := lk.args[1]? | return none
        match c.nodes[a0]?, c.nodes[a1]? with
        | some (GraphNode.const ch), some (GraphNode.const wVal) =>
          if ch.toNat != preambleRomChannel then return none
          let w := wVal.toNat
          if w + 3 != lk.args.size then return none
          match romWidth with
          | none => romWidth := some w
          | some prev => if prev != w then return none
        | _, _ => return none
      return romWidth

/-- Bottom-up `O(nodes.size)` pass computing, for each node index `i`, whether the DAG rooted at
`nodes[i]` transitively references any `Main` column (`GraphNode.var .main _ _`). -/
def sysNodesRefMain (nodes : Array GraphNode) : Array Bool := Id.run do
  let mut refs : Array Bool := Array.mkEmpty nodes.size
  for node in nodes do
    let r := match node with
      | .var .main _ _ => true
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
def sysHasPrepMainArgLookup (c : SysCircuit) : Bool :=
  if c.preprocessedHeight == 0 || c.lookups.isEmpty then false
  else
    let refs := sysNodesRefMain c.nodes
    c.lookups.any fun lk => lk.args.any fun a => refs.getD a false

/-- True iff `c` is an unsegmented ROM / witness-valued fixed-address circuit (sound only for
1 shard): no `MEMSEG = 16` boundary lookup, and EITHER an explicit `ROM = 2` receive pull OR
`preprocessedHeight > 0` with a lookup whose `args` transitively reference a `Main` column. -/
def circuitHasUnsegmentedRomPull (c : SysCircuit) : Bool :=
  (circuitMemsegWidth? c).isNone &&
    (c.lookups.any (isSysRomPullLookup c) || sysHasPrepMainArgLookup c)

/-- True iff any circuit in `sys` is an unsegmented `<ROM:w>` circuit (sound only for 1 shard). -/
def systemHasUnsegmentedRom (sys : StarkSystem) : Bool :=
  sys.circuits.any circuitHasUnsegmentedRomPull

/-- True iff `lk` is a `CALL`-channel receive pull: multiplicity is `Neg (Var Main Current _)`
and `args[0]` is `Const 1`. Exact parity with `PinnedVerifier.isCallPullLookup`. -/
def isSysCallPullLookup (c : SysCircuit) (lk : CompiledLookup) : Bool :=
  let multOk := match c.nodes[lk.multiplicity]? with
    | some (GraphNode.neg inner) =>
      match c.nodes[inner]? with
      | some (GraphNode.var ColSource.main RowOffset.current _) => true
      | _ => false
    | _ => false
  let chOk := match lk.args[0]? with
    | some a0 =>
      match c.nodes[a0]? with
      | some (GraphNode.const tag) => tag.toNat == preambleCallChannel
      | _ => false
    | none => false
  multOk && chOk

/-- Full Rust-parity `K`-lane logical entry weight per row of `c` for `MAX_BATCH_ROWS` (`2^39`)
accounting (exact parity with `PinnedVerifier.circuitRowWeightFull` and
`crates/aiur/src/trace/stark/batch.rs:circuit_row_weight`):
- `1` for preprocessed fixed-table circuits;
- `K = romLanes w` for vectorized `<ROM:w>` circuits (segmented or unsegmented);
- `max callPulls 1` for non-preprocessed, non-ROM function circuits (`K`-lane `CALL`-pull chips). -/
def preambleCircuitRowWeight (c : SysCircuit) : Nat :=
  if c.preprocessedHeight != 0 then 1
  else
    match circuitRomWidth? c with
    | some w =>
      let k := romLanes w
      let expectedLookups := if (circuitMemsegWidth? c).isSome then k + 2 else k
      if decide (k > 1) && (c.lookups.size == expectedLookups) &&
          (c.mainWidth == 1 + k * (w + 2)) then k
      else 1
    | none =>
      let callPulls := c.lookups.foldl (init := 0) fun acc lk =>
        if isSysCallPullLookup c lk then acc + 1 else acc
      max callPulls 1

theorem one_le_preambleCircuitRowWeight (c : SysCircuit) : 1 ≤ preambleCircuitRowWeight c := by
  unfold preambleCircuitRowWeight
  split
  · exact Nat.le_refl 1
  · split
    · rename_i w _
      dsimp only
      by_cases hcond :
          (decide (romLanes w > 1) &&
            (c.lookups.size ==
              if (circuitMemsegWidth? c).isSome then romLanes w + 2 else romLanes w) &&
            (c.mainWidth == 1 + romLanes w * (w + 2))) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        omega
      · simp only [hcond]
        exact Nat.le_refl 1
    · exact Nat.le_max_right _ 1

/-- Collect all distinct `MEMSEG = 16` ROM payload widths declared by `sys.circuits`. -/
def romWidthsOfSystem (sys : StarkSystem) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for c in sys.circuits do
    if let some w := circuitMemsegWidth? c then
      if !out.contains w then
        out := out.push w
  return out

/-- One closure pair `(pull, push)` after a pair of width `prevW` ending at `prevB` (if
`hasPrev`): `pull` has multiplicity `-1` and `push` `1`, both are `[16, w, ·]`, the interval
`[a, b)` is nonempty, and the widths ascend or the intervals of one width do not overlap. The
width and end of the pair when it is admissible. -/
def closurePairStep (pull push : BatchMessage) (prevW prevB : Nat) (hasPrev : Bool) :
    Option (Nat × Nat) := do
  if pull.multiplicity.add Goldilocks.one ≠ Goldilocks.zero then none
  if push.multiplicity ≠ Goldilocks.one then none
  if pull.args.size != 3 || push.args.size != 3 then none
  let pullCh ← pull.args[0]?
  let pushCh ← push.args[0]?
  if pullCh.toNat != MEMSEG_CHANNEL || pushCh.toNat != MEMSEG_CHANNEL then none
  let pullW ← pull.args[1]?
  let pushW ← push.args[1]?
  let w := pullW.toNat
  if pushW.toNat != w then none
  let pullA ← pull.args[2]?
  let pushB ← push.args[2]?
  let a := pullA.toNat
  let b := pushB.toNat
  if a ≥ b then none
  if hasPrev then
    if w < prevW then none
    if w == prevW && a < prevB then none
  some (w, b)

/-- The `remaining` closure pairs from pair `i` on (messages `2 i` and `2 i + 1`), after a pair
of width `prevW` ending at `prevB` (if `hasPrev`), each admissible (`closurePairStep`).
Structural in `remaining`, so a concrete list reduces by `decide`. -/
def closurePairsFrom (messages : Array BatchMessage) :
    (remaining i prevW prevB : Nat) → (hasPrev : Bool) → Bool
  | 0, _, _, _, _ => true
  | remaining + 1, i, prevW, prevB, hasPrev =>
    match messages[2 * i]?, messages[2 * i + 1]? with
    | some pull, some push =>
      match closurePairStep pull push prevW prevB hasPrev with
      | some (w, b) => closurePairsFrom messages remaining (i + 1) w b true
      | none => false
    | _, _ => false

/-- Validate `MEMSEG = 16` closure pairs (`StarkVerifier.lean:706-731`, `batch.rs`):
even message list (at most `MAX_CLOSURE_PAIRS` pairs) paired as
`(pull -1 [16, w, a], push +1 [16, w, b])` with **strict** `a < b` (rejecting empty
`a == b` no-op grinding intervals) and strictly ascending widths or non-overlapping
intervals `prevB ≤ a`. -/
def checkClosurePairs (messages : Array BatchMessage) : Bool :=
  if messages.size % 2 != 0 || messages.size > 2 * MAX_CLOSURE_PAIRS then false
  else closurePairsFrom messages (messages.size / 2) 0 0 0 false

/-- An admissible pair has a pull of multiplicity `-1` (`pull + 1 = 0`) and a push of
multiplicity `1`. -/
theorem closurePairStep_multiplicities {pull push : BatchMessage} {prevW prevB : Nat}
    {hasPrev : Bool} {x : Nat × Nat} (h : closurePairStep pull push prevW prevB hasPrev = some x) :
    pull.multiplicity.add Goldilocks.one = Goldilocks.zero ∧
      push.multiplicity = Goldilocks.one := by
  by_cases h1 : pull.multiplicity.add Goldilocks.one = Goldilocks.zero
  · refine ⟨h1, ?_⟩
    by_cases h2 : push.multiplicity = Goldilocks.one
    · exact h2
    · simp [closurePairStep, h1, h2] at h
  · simp [closurePairStep, h1] at h

/-- **Every message of accepted closure pairs has multiplicity `±1`**: message `2 j` is a pull
(`m + 1 = 0`) and message `2 j + 1` a push (`m = 1`), for every pair `j` the run covers. -/
theorem closurePairsFrom_multiplicities {messages : Array BatchMessage} :
    ∀ (remaining i prevW prevB : Nat) (hasPrev : Bool),
      closurePairsFrom messages remaining i prevW prevB hasPrev = true →
      ∀ j, i ≤ j → j < i + remaining →
        (∃ pull, messages[2 * j]? = some pull ∧
          pull.multiplicity.add Goldilocks.one = Goldilocks.zero) ∧
        (∃ push, messages[2 * j + 1]? = some push ∧ push.multiplicity = Goldilocks.one) := by
  intro remaining
  induction remaining with
  | zero => intro i _ _ _ _ j hij hj; exact absurd hj (by omega)
  | succ r ih =>
    intro i prevW prevB hasPrev h j hij hj
    simp only [closurePairsFrom] at h
    cases hpull : messages[2 * i]? with
    | none => simp [hpull] at h
    | some pull =>
      cases hpush : messages[2 * i + 1]? with
      | none => simp [hpull, hpush] at h
      | some push =>
        simp only [hpull, hpush] at h
        cases hstep : closurePairStep pull push prevW prevB hasPrev with
        | none => simp [hstep] at h
        | some x =>
          obtain ⟨w, b⟩ := x
          simp only [hstep] at h
          by_cases hji : j = i
          · subst hji
            obtain ⟨hm1, hm2⟩ := closurePairStep_multiplicities hstep
            exact ⟨⟨pull, hpull, hm1⟩, ⟨push, hpush, hm2⟩⟩
          · exact ih (i + 1) w b true h j (by omega) (by omega)

/-- **Every message `checkClosurePairs` accepts has multiplicity `±1`**: `m + 1 = 0` or
`m = 1`. -/
theorem checkClosurePairs_multiplicities {messages : Array BatchMessage}
    (h : checkClosurePairs messages = true) :
    ∀ k (hk : k < messages.size),
      messages[k].multiplicity.add Goldilocks.one = Goldilocks.zero ∨
        messages[k].multiplicity = Goldilocks.one := by
  intro k hk
  unfold checkClosurePairs at h
  split at h
  · cases h
  · rename_i hbad
    have heven : messages.size % 2 = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or] at hbad
      omega
    have hall := closurePairsFrom_multiplicities (messages.size / 2) 0 0 0 false h (k / 2)
      (Nat.zero_le _) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · have hkj : 2 * (k / 2) = k := by omega
      obtain ⟨⟨pull, hp, hm⟩, -⟩ := hall
      rw [hkj, Array.getElem?_eq_getElem hk] at hp
      cases hp
      exact Or.inl hm
    · have hkj : 2 * (k / 2) + 1 = k := by omega
      obtain ⟨-, ⟨push, hp, hm⟩⟩ := hall
      rw [hkj, Array.getElem?_eq_getElem hk] at hp
      cases hp
      exact Or.inr hm

/-- Maximum number of public claims per shard (`Pinned.MAX_SHARD_CLAIMS`). -/
def PREAMBLE_MAX_SHARD_CLAIMS : Nat := 1

/-- Longest lookup message of `sys.circuits`, at least `3` (`Verifier.messageLenMax`). -/
def sysMessageLenMax (sys : StarkSystem) : Nat :=
  sys.circuits.foldl (fun acc c => c.lookups.foldl (fun a l => max a l.args.size) acc) 3

/-- Validate batch preamble bounds (`StarkVerifier.lean:815-901`, `batch.rs`),
returning `true` iff shard count, `C6`-weighted total batch rows `≤ MAX_BATCH_ROWS`,
per-shard activation/degree/claim counts and claim lengths, active fixed-table requirements
(rejecting inactive preprocessed circuits unless `allowInactivePrep = true` in a raw `multi-stark`
test harness), `MEMSEG` closure pairs, and closure-pair ROM widths + shard-proportional pair count
bound all hold. When `allowBelowFloor = false` (default), also enforces the full Aiur security
floor and proved inner preset (`checkSystem`). Optional `maxLogDeg` caps trace log-degree
(default `StarkSystem.unpinnedMaxLogDegree`, `31 - logBlowup`). -/
def validatePreambleWithFloor (sys : StarkSystem) (batch : BatchProof)
    (maxLogDeg : Nat := sys.unpinnedMaxLogDegree)
    (allowBelowFloor : Bool := false)
    (allowInactivePrep : Bool := false) : Bool :=
  let headers := batch.preamble.headers
  let messages := batch.preamble.messages
  if !checkSystemWithFloor sys allowBelowFloor then false
  else if headers.size == 0 || headers.size > MAX_BATCH_SHARDS then false
  else if batch.proofs.size != headers.size then false
  else if !checkClosurePairs messages then false
  else if systemHasUnsegmentedRom sys && headers.size != 1 then false
  else
    Id.run do
      let romWidths := romWidthsOfSystem sys
      let maxLen := sysMessageLenMax sys
      let numPairs := messages.size / 2
      if numPairs > headers.size * romWidths.size then return false
      for i in [0:numPairs] do
        let some pull := messages[2 * i]? | return false
        let some wVal := pull.args[1]? | return false
        if !romWidths.contains wVal.toNat then return false
      let mut totalRows : Nat := 0
      for h in headers do
        if h.active.size != sys.circuits.size then return false
        if h.claims.size > PREAMBLE_MAX_SHARD_CLAIMS then return false
        if !h.claims.all (fun cl => decide (cl.size ≤ maxLen)) then return false
        let activeCount := h.active.foldl (fun acc b => if b then acc + 1 else acc) 0
        if activeCount == 0 || h.logDegrees.size != activeCount then return false
        if h.stage1Trace.size != 1 then return false
        let mut degPos : Nat := 0
        for ci in [0:sys.circuits.size] do
          let some act := h.active[ci]? | return false
          let some c := sys.circuits[ci]? | return false
          let some prepIdx := sys.preprocessedIndices[ci]? | return false
          if act then
            let some ld := h.logDegrees[degPos]? | return false
            degPos := degPos + 1
            if ld > maxLogDeg || ld + sys.params.logBlowup > 32 then return false
            if c.preprocessedHeight != 0 && (1 <<< ld) != c.preprocessedHeight then return false
            totalRows := totalRows + (1 <<< ld) * preambleCircuitRowWeight c
            if totalRows > MAX_BATCH_ROWS then return false
          else
            -- Reject inactive preprocessed/fixed-table circuits (parity with `StarkVerifier.lean:470,484` & `batch.rs:283`)
            if !allowInactivePrep && (c.preprocessedHeight != 0 || prepIdx.isSome) then return false
      return true

/-- Production batch preamble validation (strictly enforcing the Aiur security floor
and rejecting inactive preprocessed circuits). -/
def validatePreamble (sys : StarkSystem) (batch : BatchProof)
    (maxLogDeg : Nat := sys.unpinnedMaxLogDegree) : Bool :=
  validatePreambleWithFloor sys batch maxLogDeg false false

/-! ## Regression Controls: Finding 11 (Unsegmented ROM) & Finding 12 (`K`-Lane Row Weights) -/

section RegressionControls

private def testRustUnsegRom1 : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 6
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .main .current 0,
      GraphNode.var .main .current 1,
      GraphNode.var .main .current 2,
      GraphNode.neg 4
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] }

private def testWideStageUnsegRom1 : SysCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 7
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 0),
      GraphNode.var .main .current 0,
      GraphNode.sub 0 1,
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .preprocessed .current 0,
      GraphNode.var .main .current 1
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] }

private def testSegRom1 : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 8
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 2),
      GraphNode.const (Goldilocks.ofNat 1),
      GraphNode.var .main .current 0,
      GraphNode.var .main .current 1,
      GraphNode.var .main .current 2,
      GraphNode.neg 4,
      GraphNode.const (Goldilocks.ofNat MEMSEG_CHANNEL),
      GraphNode.var .main .current 3
    ]
    zeros := #[]
    lookups := #[
      { multiplicity := 5, args := #[0, 1, 2, 3] },
      { multiplicity := 7, args := #[6, 1, 2] }
    ] }

private def testCallPullSysCircuit (k : Nat) (prepHeight : Nat := 0) : SysCircuit :=
  let nodes : Array GraphNode := #[
    GraphNode.const (Goldilocks.ofNat 1),
    GraphNode.var .main .current 0,
    GraphNode.neg 1
  ]
  let lookups : Array CompiledLookup := Array.replicate k { multiplicity := 2, args := #[0, 1] }
  { mainWidth := max 1 k
    preprocessedWidth := if prepHeight == 0 then 0 else 1
    preprocessedHeight := prepHeight
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes, zeros := #[], lookups }

private def testVecRomSysCircuit (w k : Nat) (segmented : Bool) : SysCircuit :=
  let nodes : Array GraphNode := #[
    GraphNode.const (Goldilocks.ofNat 2),
    GraphNode.const (Goldilocks.ofNat w),
    GraphNode.var .main .current 0,
    GraphNode.neg 2,
    GraphNode.const (Goldilocks.ofNat MEMSEG_CHANNEL),
    GraphNode.var .main .current 1
  ]
  let romArgs := #[0, 1, 2] ++ Array.replicate w 2
  let romLookups : Array CompiledLookup := Array.replicate k { multiplicity := 3, args := romArgs }
  let lookups := if segmented then
    romLookups ++ #[
      { multiplicity := 5, args := #[4, 1, 2] },
      { multiplicity := 3, args := #[4, 1, 2] }
    ]
  else romLookups
  { mainWidth := 1 + k * (w + 2)
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes, zeros := #[], lookups }

private def mkTestSys (c : SysCircuit) : StarkSystem :=
  let circuits := #[c]
  let hasPrep := c.preprocessedHeight != 0
  { vkDigest := computeVkDigest circuits
    params :=
      { logBlowup := 2
        capHeight := 0
        logFinalPolyLen := 0
        maxLogArity := 1
        numQueries := 128
        commitPowBits := 0
        queryPowBits := 20 }
    circuits
    preprocessedCommit := if hasPrep then some #[default] else none
    preprocessedIndices := #[if hasPrep then some 0 else none] }

private def mkTestBatch (numShards : Nat) : BatchProof :=
  let hdr : ShardHeader :=
    { active := #[true]
      stage1Trace := #[default]
      logDegrees := #[4]
      claims := #[] }
  let sp : ShardProof :=
    { active := #[true]
      commitments := default
      intermediateAccumulators := #[]
      logDegrees := #[4]
      openingProof :=
        { commitPhaseCommits := #[]
          commitPowWitnesses := #[]
          inputOpenings := #[]
          commitPhaseOpenings := #[]
          finalPoly := #[]
          queryPowWitness := default }
      quotientOpenedValues := #[]
      preprocessedOpenedValues := none
      stage1OpenedValues := #[]
      stage2OpenedValues := #[] }
  { preamble :=
      { headers := Array.replicate numShards hdr
        messages := #[] }
    proofs := Array.replicate numShards sp }

-- Finding 11 & Alpha-8: unsegmented ROM multi-shard rejection
#guard circuitHasUnsegmentedRomPull testRustUnsegRom1 == true
#guard circuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true
#guard circuitHasUnsegmentedRomPull testSegRom1 == false

#guard validatePreamble (mkTestSys testRustUnsegRom1) (mkTestBatch 2) == false
#guard validatePreamble (mkTestSys testRustUnsegRom1) (mkTestBatch 1) == true

#guard validatePreamble (mkTestSys testWideStageUnsegRom1) (mkTestBatch 2) == false
#guard validatePreamble (mkTestSys testWideStageUnsegRom1) (mkTestBatch 1) == true

#guard validatePreamble (mkTestSys testSegRom1) (mkTestBatch 2) == true

-- Finding 12: K-lane CALL-pull & segmented/unsegmented vectorized ROM row weights
#guard preambleCircuitRowWeight (testCallPullSysCircuit 0) == 1
#guard preambleCircuitRowWeight (testCallPullSysCircuit 1) == 1
#guard preambleCircuitRowWeight (testCallPullSysCircuit 4) == 4
#guard preambleCircuitRowWeight (testCallPullSysCircuit 8 65536) == 1
#guard preambleCircuitRowWeight (testVecRomSysCircuit 4 8 true) == 8
#guard preambleCircuitRowWeight (testVecRomSysCircuit 8 4 false) == 4

-- Finding 16B: off-preset heuristic parameters `(lb=3, q=78, qpow=20)` rejected by `checkParams`
#guard checkParams
    { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
      numQueries := 78, commitPowBits := 0, queryPowBits := 20 } == false
#guard checkParams
    { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
      numQueries := 128, commitPowBits := 0, queryPowBits := 20 } == true

-- Finding 17B: `Periodic.Compact`-style (`preprocessedHeight > 0`, `args = [Var Prep 2, Var Prep 3, Var Main 1]`)
-- is flagged & rejected at 2 shards / accepted at 1 shard; read-only fixed table is NOT flagged.
private def testPeriodicCompactCircuit : SysCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 8
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 0),
      GraphNode.var .preprocessed .current 0, -- selL
      GraphNode.var .preprocessed .current 2, -- bus_code
      GraphNode.var .preprocessed .current 3, -- addr
      GraphNode.var .main .current 0,         -- count
      GraphNode.var .main .current 1,         -- val_0
      GraphNode.mul 1 4,                      -- selL * count
      GraphNode.sub 0 6                       -- 0 - selL * count
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] }

private def testReadOnlyFixedTableCircuit : SysCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 5
    nodes := #[
      GraphNode.const (Goldilocks.ofNat 3),   -- fixed-table channel tag
      GraphNode.var .preprocessed .current 0, -- fixed col 0
      GraphNode.var .preprocessed .current 1, -- fixed col 1
      GraphNode.var .main .current 0,         -- multiplicity count
      GraphNode.neg 3                         -- -count
    ]
    zeros := #[]
    lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] }

#guard circuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true
#guard validatePreamble (mkTestSys testPeriodicCompactCircuit) (mkTestBatch 2) == false
#guard validatePreamble (mkTestSys testPeriodicCompactCircuit) (mkTestBatch 1) == true

#guard circuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false
#guard validatePreamble (mkTestSys testReadOnlyFixedTableCircuit) (mkTestBatch 2) == true

end RegressionControls

end Ix.Cert.MultiStark

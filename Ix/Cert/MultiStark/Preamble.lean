import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.Wire
import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.AdmissionSpec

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

open Cryptix.CertiFRI.P3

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

/-- Project a `SysCircuit` into the single-source `AdmissionSpec.CircuitView`. -/
def SysCircuit.toAdmissionView (c : SysCircuit) : AdmissionSpec.CircuitView where
  mainWidth := c.mainWidth
  preprocessedHeight := c.preprocessedHeight
  nodes := c.nodes.map fun n => match n with
    | .const v => .const v.toNat
    | .var src off col =>
      let sv : AdmissionSpec.ColSourceView := match src with
        | .preprocessed => .preprocessed
        | .main => .main
        | .stage2 => .stage2
      .var ⟨sv, off == .next, col⟩
    | .publicInput idx => .publicInput idx
    | .isFirstRow => .isFirstRow
    | .isLastRow => .isLastRow
    | .isTransition => .isTransition
    | .add a b => .add a b
    | .sub a b => .sub a b
    | .mul a b => .mul a b
    | .neg a => .neg a
  zeros := c.zeros
  lookups := c.lookups.map fun lk => ⟨lk.multiplicity, lk.args⟩

/-- `C6` vectorized ROM lane schedule (delegated directly to `AdmissionSpec`). -/
def romLanes (w : Nat) : Nat := AdmissionSpec.romLanes w

/-- Canonical segmented `<ROM:w>` width verifier (delegated directly to `AdmissionSpec`). -/
def circuitMemsegWidth? (c : SysCircuit) : Option Nat :=
  AdmissionSpec.circuitMemsegWidth? c.toAdmissionView

/-- Segmented-`<ROM:w>` lower-bound per-row weight retained for `FixedIxvmKey.circuitRowWeightKLane_bounds`.
`validatePreambleWithFloor` enforces the full single-source `K`-lane weight `preambleCircuitRowWeight`. -/
def circuitRowWeight (c : SysCircuit) : Nat :=
  match circuitMemsegWidth? c with
  | some w =>
    let k := romLanes w
    if k > 1 && c.mainWidth == 1 + k * (w + 2) then k else 1
  | none => 1

/-- Extract the ROM payload width from a `<ROM:w>` `SysCircuit` (delegated directly to `AdmissionSpec`). -/
def circuitRomWidth? (c : SysCircuit) : Option Nat :=
  AdmissionSpec.circuitRomWidth? c.toAdmissionView

/-- True iff `c` has `preprocessedHeight > 0` and at least one lookup whose `args` transitively
reference a `Main` column (delegated directly to `AdmissionSpec`). -/
def sysHasPrepMainArgLookup (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasPrepMainArgLookup c.toAdmissionView

/-- True iff `c` is a non-canonical circuit emitting a forbidden `MEMSEG = 16` lookup (Beta-31 V1). -/
def circuitHasForbiddenMemseg (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasForbiddenMemseg c.toAdmissionView

/-- True iff any circuit in `sys` carries a forbidden non-canonical `MEMSEG = 16` lookup
(delegated directly to `AdmissionSpec.systemHasForbiddenMemseg`, closing F58 V1 & F59 V3b). -/
def systemHasForbiddenMemseg (sys : StarkSystem) : Bool :=
  AdmissionSpec.systemHasForbiddenMemseg (sys.circuits.map SysCircuit.toAdmissionView)

/-- True iff `c` is an unsegmented ROM / witness-valued fixed-address circuit (delegated directly
to `AdmissionSpec`, closing F31/F34/F40/`#437`/Beta-31). -/
def circuitHasUnsegmentedRomPull (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasUnsegmentedRomPull c.toAdmissionView

/-- True iff any circuit in `sys` is an unsegmented `<ROM:w>` circuit (sound only for 1 shard). -/
def systemHasUnsegmentedRom (sys : StarkSystem) : Bool :=
  sys.circuits.any circuitHasUnsegmentedRomPull

/-- Full Rust-parity `K`-lane logical entry weight per row of `c` (delegated directly to
`AdmissionSpec.circuitRowWeight`). -/
def preambleCircuitRowWeight (c : SysCircuit) : Nat :=
  AdmissionSpec.circuitRowWeight c.toAdmissionView

theorem one_le_preambleCircuitRowWeight (c : SysCircuit) : 1 ≤ preambleCircuitRowWeight c :=
  AdmissionSpec.one_le_circuitRowWeight c.toAdmissionView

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
  else if systemHasForbiddenMemseg sys then false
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

end Ix.Cert.MultiStark

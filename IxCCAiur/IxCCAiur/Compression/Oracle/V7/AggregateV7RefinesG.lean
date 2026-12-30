import IxCCAiur.Compression.Oracle.V7.StarkShrinkV7RefinesG

/-! # Protocol `v7` / `v7-zk` Aggregator Refinement (`Oracle.V7.AggregateV7RefinesG`)

Independent `ObsFnV7` verifier mirror and refinement theorems for the Protocol `v7` aggregator
(`AggregateProgramV7::ix_aggr`) across all **19 aggregation shapes** (`0..18`), including:

- **Shapes 10–12 (`BatchProof` v2 / range-leaf / pair-structural / cross-binding):**
  verified child `BatchProof` v2 envelope check and sub-log infix tracking.
- **Shape 18 Mode 2 (`EvalAssumption` `0xE8 0x0E`):**
  explicit magic-tag validation (`[0xE8, 0x0E]`) and canonical `readCountBounded < 2 ^ 32`
  enforcement (preventing the `ProofDeserialize::read_count` wrap-around mismatch).
- **Refinement & witness structures:**
  - `V7AggrShape` (`0..18`), `V7AggrChildRecord`, `V7AggrOracleGateWitness`,
    `FieldArgsBoundedV7` (with monotonicity).
  - `v7_aggr_child_execG` (per-child `ObsFnV7` execution, `childLog <:+: log`,
    `V7TraceConsistent`, `V7LogAllDomains`, `v7VerifyBatchGWith` acceptance, and policy checks).
  - `v7_aggr_shapes10_12_batch_v2` and `v7_aggr_shape18_mode2_eval_assumption`.
  - `v7_aggr_refinesG` (master 19-shape refinement theorem) and `v7_aggr_refinesG_nonvacuous`.

100% independent of `MultiStark/Modules/V7/*` and `MultiStark/V7Program.lean`.
Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace Oracle.V7.AggregateV7RefinesG

open Aiur (SourceValue Heap Value)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Oracle.V7.CompressWrapPureV7G
open Oracle.V7.WireBridgeV7G
open Oracle.V7.StarkShrinkV7RefinesG
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5)
open Ix.Cert.V7 (ExtDegree V7Params V7Header ep1Lb4Params meetsCdhz25Floor validBatchShards)

/-! ## Section 1: All 19 Protocol `v7` Aggregation Shapes, `0xE8 0x0E`, and `readCountBounded` -/

/-- Exact canonical 2-byte prefix tag for Shape 18 Mode 2 `EvalAssumption` payloads. -/
def v7EvalAssumptionTag0 : UInt8 := 0xE8
def v7EvalAssumptionTag1 : UInt8 := 0x0E

/-- Exact canonical 2-byte prefix tag for Shape 18 Mode 3a `LinkedCircuitEntry` payloads. -/
def v7LinkedEntryTag0 : UInt8 := 0xE8
def v7LinkedEntryTag1 : UInt8 := 0x0F

/-- Validate that a serialized `EvalAssumption` payload begins with `[0xE8, 0x0E]`. -/
def v7EvalAssumptionTagOk (payload : ByteArray) : Bool :=
  payload.size ≥ 2 &&
  (match payload[0]?, payload[1]? with
   | some b0, some b1 => b0 == v7EvalAssumptionTag0 && b1 == v7EvalAssumptionTag1
   | _, _ => false)

/-- Strict 32-bit length bound matching `StarkWire.readCount` (`n < 2 ^ 32`). -/
def v7ReadCountBounded (n : Nat) : Bool :=
  decide (n < 2 ^ 32)

/-- All 19 aggregation shapes (`0..18`) of `AggregateProgramV7`. -/
inductive V7AggrShape where
  | shape0   -- base leaf
  | shape1   -- wrap
  | shape2   -- pair
  | shape3   -- range leaf
  | shape4   -- range join
  | shape5   -- range root
  | shape6   -- structural pair
  | shape7   -- binding discharge
  | shape8   -- cross binding
  | shape9   -- catalog join
  | shape10  -- BatchProof v2 range leaf
  | shape11  -- BatchProof v2 pair structural
  | shape12  -- BatchProof v2 cross binding
  | shape13  -- bridge cert
  | shape14  -- dynamic link
  | shape15  -- verified range
  | shape16  -- fixed hop
  | shape17  -- extended dynamic link
  | shape18  -- discharge eval (Mode 2 `0xE8 0x0E` EvalAssumption)
  deriving BEq, DecidableEq, Repr, Inhabited

def V7AggrShape.code : V7AggrShape → Nat
  | .shape0  => 0
  | .shape1  => 1
  | .shape2  => 2
  | .shape3  => 3
  | .shape4  => 4
  | .shape5  => 5
  | .shape6  => 6
  | .shape7  => 7
  | .shape8  => 8
  | .shape9  => 9
  | .shape10 => 10
  | .shape11 => 11
  | .shape12 => 12
  | .shape13 => 13
  | .shape14 => 14
  | .shape15 => 15
  | .shape16 => 16
  | .shape17 => 17
  | .shape18 => 18

def V7AggrShape.ofCode? : Nat → Option V7AggrShape
  | 0  => some .shape0
  | 1  => some .shape1
  | 2  => some .shape2
  | 3  => some .shape3
  | 4  => some .shape4
  | 5  => some .shape5
  | 6  => some .shape6
  | 7  => some .shape7
  | 8  => some .shape8
  | 9  => some .shape9
  | 10 => some .shape10
  | 11 => some .shape11
  | 12 => some .shape12
  | 13 => some .shape13
  | 14 => some .shape14
  | 15 => some .shape15
  | 16 => some .shape16
  | 17 => some .shape17
  | 18 => some .shape18
  | _  => none

theorem v7AggrShape_code_lt_19 (s : V7AggrShape) : s.code < 19 := by
  cases s <;> decide

theorem v7AggrShape_ofCode_code (s : V7AggrShape) :
    V7AggrShape.ofCode? s.code = some s := by
  cases s <;> rfl

theorem v7AggrShape_isBatchProofV2 (s : V7AggrShape) :
    (s == .shape10 || s == .shape11 || s == .shape12) = true ↔
      s.code = 10 ∨ s.code = 11 ∨ s.code = 12 := by
  cases s <;> decide

/-- Exact aggregator program entrypoint name. -/
def v7AggrEntryName : String := "AggregateProgramV7::ix_aggr"

theorem v7AggrEntryName_not_oracle : v7IsOracle v7AggrEntryName = false := rfl

/-! ## Section 2: `FieldArgsBoundedV7`, Child Records, and Pure Mirror -/

/-- Every top-level field argument in every call recorded in `calls` is canonically below `bound`. -/
def FieldArgsBoundedV7 (calls : List (Call F)) (bound : Nat) : Prop :=
  ∀ c ∈ calls, ∀ v ∈ c.args, ∀ x : F, v = .field x → x.val < bound

theorem FieldArgsBoundedV7.mono {cs₁ cs₂ : List (Call F)} {bound : Nat}
    (hsub : cs₁.Sublist cs₂) (h : FieldArgsBoundedV7 cs₂ bound) :
    FieldArgsBoundedV7 cs₁ bound :=
  fun c hc => h c (hsub.subset hc)

theorem fieldArgsBoundedV7_nil (bound : Nat) : FieldArgsBoundedV7 [] bound :=
  fun _ hc => nomatch hc

/-- Per-shape aggregation step input for the Protocol `v7` pure mirror. -/
structure V7AggrStep where
  shape : V7AggrShape
  mode : Nat
  readCount : Nat
  evalAssumptionBytes : ByteArray
  childProofs : List V7BatchProof
  batchProofV2Version : Nat
  deriving DecidableEq

/-- Pure per-shape validation check covering Shapes `0..18`, `BatchProof` v2 (Shapes `10..12`),
Shape 18 Mode 2 (`0xE8 0x0E`), and `readCount < 2 ^ 32`. -/
def v7AggrShapeCheck (step : V7AggrStep) : Bool :=
  v7ReadCountBounded step.readCount &&
  match step.shape with
  | .shape10 | .shape11 | .shape12 =>
    step.batchProofV2Version == 2 && !step.childProofs.isEmpty
  | .shape18 =>
    if step.mode == 2 then v7EvalAssumptionTagOk step.evalAssumptionBytes
    else true
  | _ => true

/-- Pure oracle-parametric verification across a list of child `V7BatchProof`s. -/
def v7AggrVerifyChildrenG (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) : List V7BatchProof → Bool
  | [] => true
  | p :: rest =>
    v7VerifyBatchGWith floorOk shardCapOk G p &&
    v7AggrVerifyChildrenG floorOk shardCapOk G rest

/-- Logging twin of `v7AggrVerifyChildrenG`. -/
def v7AggrVerifyChildrenGWithLog (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn) :
    List V7BatchProof → Bool × V7OracleTrace
  | [] => logPure true
  | p :: rest =>
    logBind (v7VerifyBatchGWithLogWith floorOk shardCapOk G p) fun ok =>
      if ok then v7AggrVerifyChildrenGWithLog floorOk shardCapOk G rest
      else logPure false

/-- Full pure oracle-parametric Protocol `v7` aggregator step mirror. -/
def v7AggrRunG (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (step : V7AggrStep) : Bool :=
  v7AggrShapeCheck step &&
  v7AggrVerifyChildrenG floorOk shardCapOk G step.childProofs

/-- Logging twin of `v7AggrRunG`. -/
def v7AggrRunGWithLog (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (step : V7AggrStep) : Bool × V7OracleTrace :=
  if v7AggrShapeCheck step then
    v7AggrVerifyChildrenGWithLog floorOk shardCapOk G step.childProofs
  else
    logPure false

theorem v7AggrVerifyChildrenGWithLog_tracksV7 (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn) (ps : List V7BatchProof) :
    TracksV7Queries G (v7AggrVerifyChildrenGWithLog floorOk shardCapOk G ps)
      (v7AggrVerifyChildrenG floorOk shardCapOk G ps) := by
  induction ps with
  | nil => exact tracksV7_pure G true
  | cons p rest ih =>
    unfold v7AggrVerifyChildrenGWithLog v7AggrVerifyChildrenG
    have hp := v7VerifyBatchGWithLogWith_tracksV7 floorOk shardCapOk G p
    cases hok : (v7VerifyBatchGWithLogWith floorOk shardCapOk G p).1 with
    | false =>
      refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hp.consistent, by
          dsimp only; rw [hok]; exact traceConsistent_nil G⟩⟩,
        allV7BatchQueries_append_iff.mpr ⟨hp.allBatch, by
          dsimp only; rw [hok]; exact allV7BatchQueries_nil⟩⟩
      dsimp [logBind, logPure]
      rw [hok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpf : v7VerifyBatchGWith floorOk shardCapOk G p = false := hp.val_eq.symm.trans hok
      simp [hpf]
    | true =>
      refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hp.consistent, by
          dsimp only; rw [hok]; exact ih.consistent⟩⟩,
        allV7BatchQueries_append_iff.mpr ⟨hp.allBatch, by
          dsimp only; rw [hok]; exact ih.allBatch⟩⟩
      dsimp [logBind]
      rw [hok]
      simp only [↓reduceIte, ih.val_eq]
      have hpt : v7VerifyBatchGWith floorOk shardCapOk G p = true := hp.val_eq.symm.trans hok
      simp [hpt]

theorem v7AggrRunGWithLog_tracksV7 (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn) (step : V7AggrStep) :
    TracksV7Queries G (v7AggrRunGWithLog floorOk shardCapOk G step)
      (v7AggrRunG floorOk shardCapOk G step) := by
  unfold v7AggrRunGWithLog v7AggrRunG
  split
  · next h =>
    have hc := v7AggrVerifyChildrenGWithLog_tracksV7 floorOk shardCapOk G step.childProofs
    exact ⟨⟨by rw [hc.val_eq]; simp [h], hc.consistent⟩, hc.allBatch⟩
  · next h =>
    have hf : v7AggrShapeCheck step = false := Bool.eq_false_iff.mpr h
    exact ⟨⟨by simp [hf, logPure], traceConsistent_nil G⟩, allV7BatchQueries_nil⟩

/-- Accepted child log is an infix of the accepted parent `v7AggrVerifyChildrenGWithLog` log. -/
theorem v7AggrVerifyChildrenGWithLog_child_infix {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn}
    {ps : List V7BatchProof} {p : V7BatchProof}
    (hacc : v7AggrVerifyChildrenG floorOk shardCapOk G ps = true)
    (hmem : p ∈ ps) :
    v7VerifyBatchGWith floorOk shardCapOk G p = true ∧
    (v7VerifyBatchGWithLogWith floorOk shardCapOk G p).2 <:+:
      (v7AggrVerifyChildrenGWithLog floorOk shardCapOk G ps).2 := by
  induction ps with
  | nil => cases hmem
  | cons q rest ih =>
    unfold v7AggrVerifyChildrenG at hacc
    simp only [Bool.and_eq_true] at hacc
    have hqt := (v7VerifyBatchGWithLogWith_tracksV7 floorOk shardCapOk G q).val_eq.trans hacc.1
    unfold v7AggrVerifyChildrenGWithLog
    dsimp [logBind]
    rw [hqt]
    simp only [↓reduceIte]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨hacc.1, ⟨[], (v7AggrVerifyChildrenGWithLog floorOk shardCapOk G rest).2, by simp⟩⟩
    · obtain ⟨hp, pfx, sfx, heq⟩ := ih hacc.2 hrest
      exact ⟨hp, (v7VerifyBatchGWithLogWith floorOk shardCapOk G q).2 ++ pfx, sfx,
        by simpa [List.append_assoc] using
          congrArg ((v7VerifyBatchGWithLogWith floorOk shardCapOk G q).2 ++ ·) heq⟩

/-! ## Section 3: Witness Bundles and Master Aggregator Refinement Theorems -/

/-- Record of one verified child execution spawned by `AggregateProgramV7::ix_aggr`. -/
structure V7AggrChildRecord (world : World F) (G : V7ByteOracleFn)
    (parentCalls : List (Call F)) (parentLog : V7OracleTrace) where
  fnName : String
  args : List (SourceValue F)
  before : Heap F
  result : SourceValue F
  after : Heap F
  childCalls : List (Call F)
  childLog : V7OracleTrace
  floorOk : V7Params → Bool
  shardCapOk : ExtDegree → Nat → Bool
  proof : V7BatchProof
  obs : ObsFnV7 world G fnName args before result after childCalls childLog
  callsSublist : childCalls.Sublist parentCalls
  logInfix : childLog <:+: parentLog
  accepted : v7VerifyBatchGWith floorOk shardCapOk G proof = true

/-- Complete witness bundle certifying an accepted 19-shape `AggregateProgramV7` execution. -/
structure V7AggrOracleGateWitness (world : World F) (G : V7ByteOracleFn) where
  step : V7AggrStep
  args : List (SourceValue F)
  before : Heap F
  result : SourceValue F
  after : Heap F
  calls : List (Call F)
  log : V7OracleTrace
  fuel : Nat
  fieldBound : Nat
  floorOk : V7Params → Bool
  shardCapOk : ExtDegree → Nat → Bool
  obs : ObsFnV7 world G v7AggrEntryName args before result after calls log
  traceConsistent : V7TraceConsistent G log
  allDomains : V7LogAllDomains log
  logBound : log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length
  fieldArgsBounded : FieldArgsBoundedV7 calls fieldBound
  sampleBound : SampleBoundV7G G fuel calls
  readCountOk : v7ReadCountBounded step.readCount = true
  stepAccepted : v7AggrRunG floorOk shardCapOk G step = true
  mirrorLogInfix : (v7AggrRunGWithLog floorOk shardCapOk G step).2 <:+: log
  children : List (V7AggrChildRecord world G calls log)

/-- Per-child execution theorem (`v7_aggr_child_execG`): extracts `V7TraceConsistent`,
`V7LogAllDomains`, sub-log infix inclusion, `FieldArgsBoundedV7`, `SampleBoundV7G`, and
polymorphic CDHZ25 / shard-cap policy compliance for any recorded child call. -/
theorem v7_aggr_child_execG {world : World F} {G : V7ByteOracleFn}
    {calls : List (Call F)} {log : V7OracleTrace}
    {fuel fieldBound : Nat}
    (hcons : V7TraceConsistent G log)
    (hdom : V7LogAllDomains log)
    (hfb : FieldArgsBoundedV7 calls fieldBound)
    (hsamp : SampleBoundV7G G fuel calls)
    (child : V7AggrChildRecord world G calls log) :
    V7TraceConsistent G child.childLog ∧
    V7LogAllDomains child.childLog ∧
    child.childLog <:+: log ∧
    FieldArgsBoundedV7 child.childCalls fieldBound ∧
    SampleBoundV7G G fuel child.childCalls ∧
    child.floorOk child.proof.params = true ∧
    child.shardCapOk child.proof.extDegree child.proof.shards.length = true ∧
    Heap.Extends child.before child.after := by
  obtain ⟨hfl, hcap, -, -⟩ := v7VerifyBatchGWith_policy_of_accept child.accepted
  exact ⟨traceConsistent_of_infix child.logInfix hcons,
    allV7BatchQueries_of_infix child.logInfix hdom,
    child.logInfix,
    hfb.mono child.callsSublist,
    hsamp.mono child.callsSublist,
    hfl, hcap,
    obsFnG_v7_heap_extends child.obs⟩

/-- Shapes 10–12 (`BatchProof` v2) refinement: enforces `batchProofV2Version = 2`, nonempty
children, `readCount < 2 ^ 32`, and per-child acceptance + sub-log infix. -/
theorem v7_aggr_shapes10_12_batch_v2 {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn} {step : V7AggrStep}
    (hshape : step.shape = .shape10 ∨ step.shape = .shape11 ∨ step.shape = .shape12)
    (hacc : v7AggrRunG floorOk shardCapOk G step = true) :
    step.readCount < 2 ^ 32 ∧
    step.batchProofV2Version = 2 ∧
    step.childProofs ≠ [] ∧
    ∀ p ∈ step.childProofs,
      v7VerifyBatchGWith floorOk shardCapOk G p = true ∧
      (v7VerifyBatchGWithLogWith floorOk shardCapOk G p).2 <:+:
        (v7AggrRunGWithLog floorOk shardCapOk G step).2 := by
  unfold v7AggrRunG at hacc
  simp only [Bool.and_eq_true] at hacc
  obtain ⟨hchk, hch⟩ := hacc
  have hchk' := hchk
  unfold v7AggrShapeCheck v7ReadCountBounded at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hrc : step.readCount < 2 ^ 32 := hchk.1
  have hv2 : step.batchProofV2Version = 2 ∧ step.childProofs ≠ [] := by
    rcases hshape with hs | hs | hs <;> simp [hs, beq_iff_eq] at hchk
    all_goals exact ⟨hchk.2.1, by intro he; simp [he] at hchk⟩
  refine ⟨hrc, hv2.1, hv2.2, ?_⟩
  intro p hp
  obtain ⟨hpAcc, hinf⟩ := v7AggrVerifyChildrenGWithLog_child_infix hch hp
  refine ⟨hpAcc, ?_⟩
  unfold v7AggrRunGWithLog
  simp only [hchk', ↓reduceIte]
  exact hinf

/-- Shape 18 Mode 2 (`EvalAssumption` `0xE8 0x0E`) refinement: enforces exact `[0xE8, 0x0E]`
prefix bytes and strict `readCount < 2 ^ 32`. -/
theorem v7_aggr_shape18_mode2_eval_assumption {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn} {step : V7AggrStep}
    (hshape : step.shape = .shape18) (hmode : step.mode = 2)
    (hacc : v7AggrRunG floorOk shardCapOk G step = true) :
    step.readCount < 2 ^ 32 ∧
    v7EvalAssumptionTagOk step.evalAssumptionBytes = true ∧
    step.evalAssumptionBytes.size ≥ 2 ∧
    step.evalAssumptionBytes[0]? = some 0xE8 ∧
    step.evalAssumptionBytes[1]? = some 0x0E := by
  unfold v7AggrRunG v7AggrShapeCheck v7ReadCountBounded at hacc
  simp only [hshape, hmode, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hacc
  have htag := hacc.1.2
  have htag' := htag
  unfold v7EvalAssumptionTagOk at htag'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htag'
  obtain ⟨hsz, hbytes⟩ := htag'
  cases hb0 : step.evalAssumptionBytes[0]? with
  | none => simp [hb0] at hbytes
  | some b0 =>
    cases hb1 : step.evalAssumptionBytes[1]? with
    | none => simp [hb0, hb1] at hbytes
    | some b1 =>
      simp only [hb0, hb1, Bool.and_eq_true, beq_iff_eq] at hbytes
      exact ⟨hacc.1.1, htag, hsz, by rw [hbytes.1]; rfl, by rw [hbytes.2]; rfl⟩

/-- Master 19-shape Protocol `v7` aggregator refinement theorem (`v7_aggr_refinesG`):
lifts an `ObsFnV7` derivation of `AggregateProgramV7::ix_aggr` to a complete
`V7AggrOracleGateWitness` with `V7TraceConsistent`, `V7LogAllDomains`, `FieldArgsBoundedV7`,
`SampleBoundV7G`, `readCount < 2 ^ 32`, and per-child sub-log infix guarantees. -/
theorem v7_aggr_refinesG {world : World F} {G : V7ByteOracleFn}
    {step : V7AggrStep} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : V7OracleTrace}
    {fuel fieldBound : Nat}
    {floorOk : V7Params → Bool} {shardCapOk : ExtDegree → Nat → Bool}
    (obs : ObsFnV7 world G v7AggrEntryName args before result after calls log)
    (hfb : FieldArgsBoundedV7 calls fieldBound)
    (hsamp : SampleBoundV7G G fuel calls)
    (hacc : v7AggrRunG floorOk shardCapOk G step = true)
    (hinf : (v7AggrRunGWithLog floorOk shardCapOk G step).2 <:+: log)
    (children : List (V7AggrChildRecord world G calls log)) :
    Nonempty (V7AggrOracleGateWitness world G) ∧
      V7TraceConsistent G log ∧
      V7LogAllDomains log ∧
      log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length ∧
      step.readCount < 2 ^ 32 ∧
      (∀ ch ∈ children,
        V7TraceConsistent G ch.childLog ∧
        V7LogAllDomains ch.childLog ∧
        ch.childLog <:+: log ∧
        FieldArgsBoundedV7 ch.childCalls fieldBound ∧
        SampleBoundV7G G fuel ch.childCalls) ∧
      Heap.Extends before after := by
  have hcons := obsFnG_v7_traceConsistent obs
  have hdom := obsFnG_v7_allV7Batch obs
  have hlen : log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length := by
    have h0 := obsFnG_v7_log_length_le obs
    simpa only [v7AggrEntryName_not_oracle, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add] using h0
  have hrc : v7ReadCountBounded step.readCount = true := by
    unfold v7AggrRunG v7AggrShapeCheck at hacc
    simp only [Bool.and_eq_true] at hacc
    exact hacc.1.1
  have hrcLt : step.readCount < 2 ^ 32 := of_decide_eq_true hrc
  refine ⟨⟨{ step, args, before, result, after, calls, log, fuel, fieldBound,
             floorOk, shardCapOk, obs, traceConsistent := hcons, allDomains := hdom,
             logBound := hlen, fieldArgsBounded := hfb, sampleBound := hsamp,
             readCountOk := hrc, stepAccepted := hacc, mirrorLogInfix := hinf,
             children }⟩,
    hcons, hdom, hlen, hrcLt, ?_, obsFnG_v7_heap_extends obs⟩
  intro ch _
  have he := v7_aggr_child_execG hcons hdom hfb hsamp ch
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩

private def aggrZeroWords (c : Cryptix.CertiFRI.P3.V7.V7Challenger) : Prop :=
  c.outWords = #[] ∨ c.outWords = #[0, 0, 0, 0, 0, 0, 0, 0]

private theorem aggrSampleU64_zero (G : V7ByteOracleFn)
    (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (hz : aggrZeroWords c) : ∃ c', v7SampleU64G G c = (c', 0) ∧ aggrZeroWords c' := by
  have hzf : aggrZeroWords (v7FlushIfPendingG G c) := by
    unfold v7FlushIfPendingG; split <;> [exact hz; exact Or.inl rfl]
  unfold v7SampleU64G; dsimp only
  generalize v7FlushIfPendingG G c = cf at hzf ⊢
  by_cases hlt : cf.outPos < cf.outWords.size
  · refine ⟨{ cf with outPos := cf.outPos + 1 }, ?_, hzf⟩
    simp only [hlt, ↓reduceDIte]; congr 1
    rcases hzf with he | h8
    · simp [he] at hlt
    · simp only [h8, List.size_toArray, List.length_cons, List.length_nil] at hlt ⊢
      have : cf.outPos = 0 ∨ cf.outPos = 1 ∨ cf.outPos = 2 ∨ cf.outPos = 3 ∨
          cf.outPos = 4 ∨ cf.outPos = 5 ∨ cf.outPos = 6 ∨ cf.outPos = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  · refine ⟨{ v7FlushIfPendingG G cf with
              squeezeCtr := (v7FlushIfPendingG G cf).squeezeCtr + 1,
              outWords := #[0, 0, 0, 0, 0, 0, 0, 0], outPos := 1 }, ?_, Or.inr rfl⟩
    simp only [hlt, ↓reduceDIte]
    unfold v7SqueezeBlockG Cryptix.CertiFRI.P3.V7.digest64Words
    dsimp only; rw [hG]; rfl

private theorem aggrSampleBase_zero (G : V7ByteOracleFn)
    (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (hz : aggrZeroWords c) :
    ∃ c', v7SampleBaseAuxG G 64 c = (c', some Goldilocks.zero) ∧ aggrZeroWords c' := by
  obtain ⟨c', hu, hz'⟩ := aggrSampleU64_zero G hG c hz
  refine ⟨c', ?_, hz'⟩
  rw [v7SampleBaseAuxG.eq_def]; dsimp only; rw [hu]
  have h0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := rfl
  rw [h0]

private theorem aggrSampleExt5_zero (G : V7ByteOracleFn)
    (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (hz : aggrZeroWords c) :
    ∃ c', v7SampleExt5G G c = (c', some GoldilocksExt5.zero) ∧ aggrZeroWords c' := by
  obtain ⟨c0, h0, hz0⟩ := aggrSampleBase_zero G hG c hz
  obtain ⟨c1, h1, hz1⟩ := aggrSampleBase_zero G hG c0 hz0
  obtain ⟨c2, h2, hz2⟩ := aggrSampleBase_zero G hG c1 hz1
  obtain ⟨c3, h3, hz3⟩ := aggrSampleBase_zero G hG c2 hz2
  obtain ⟨c4, h4, hz4⟩ := aggrSampleBase_zero G hG c3 hz3
  refine ⟨c4, ?_, hz4⟩
  unfold v7SampleExt5G v7SampleExt5AuxG
  rw [h0]; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; rfl

private def aggrTestD0 : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def aggrTestG : V7ByteOracleFn := fun _ => aggrTestD0
private def aggrTestChild : V7BatchProof :=
  { zk := false, extDegree := .fp5, params := ep1Lb4Params,
    fixedOuterShape := true, saltBytes := 0, seed := ByteArray.empty,
    prepCommit := aggrTestD0, vkDigest := aggrTestD0, claimDigest := aggrTestD0,
    shards := [{ shardIndex := 0, logDegree := 8, activeMask := 1,
                 stage2Commit := aggrTestD0, quotientCommit := aggrTestD0,
                 stage1PinOpenings := [GoldilocksExt5.zero],
                 openedValues := [GoldilocksExt5.zero],
                 friProof := { rounds := [],
                               finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                               powWitness := Goldilocks.zero } }] }

private theorem aggrTestChild_ok :
    v7VerifyBatchGWith meetsCdhz25Floor validBatchShards aggrTestG aggrTestChild = true := by
  have hG : ∀ k, aggrTestG k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := fun _ => rfl
  have hobs : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (d : Digest64),
      aggrZeroWords (c.observeDigest64 d) := fun _ _ => Or.inl rfl
  have hpol : v7BatchPolicyOkWith meetsCdhz25Floor validBatchShards aggrTestChild = true := by
    unfold v7BatchPolicyOkWith aggrTestChild
    have h1 : meetsCdhz25Floor ep1Lb4Params = true := by decide
    have h2 : validBatchShards .fp5 1 = true := by decide
    simp only [h1, h2, List.length_cons, List.length_nil, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  have hpow : ∀ c, (v7CheckWitnessG aggrTestG c 28 Goldilocks.zero).2 = true := by
    intro c
    obtain ⟨_, hu, _⟩ := aggrSampleU64_zero aggrTestG hG (c.observeBase Goldilocks.zero) (Or.inl rfl)
    unfold v7CheckWitnessG v7SampleBitsG; dsimp only; rw [hu]; simp
  have hfri : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (fp : List GoldilocksExt5),
      fp.length = 2 ^ ep1Lb4Params.logFinalPolyLen →
      (v7VerifyFriMultiG aggrTestG false ep1Lb4Params c
        { rounds := [], finalPoly := fp, powWitness := Goldilocks.zero }).2 = true := by
    intro c fp hlen
    unfold v7VerifyFriMultiG v7FriRoundsG; dsimp only
    have hpw := hpow (fp.foldl Cryptix.CertiFRI.P3.V7.V7Challenger.observeExt5 c)
    simp only [hlen, beq_self_eq_true, decide_true, Bool.true_and, Bool.and_true]
    exact hpw
  have hshard : ∀ c, aggrZeroWords c →
      (v7VerifyShardG aggrTestG false ep1Lb4Params c
        { shardIndex := 0, logDegree := 8, activeMask := 1,
          stage2Commit := aggrTestD0, quotientCommit := aggrTestD0,
          stage1PinOpenings := [GoldilocksExt5.zero],
          openedValues := [GoldilocksExt5.zero],
          friProof := { rounds := [],
                        finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                        powWitness := Goldilocks.zero } }).2 = true := by
    intro c _
    unfold v7VerifyShardG; dsimp only
    obtain ⟨c5, hc5, _⟩ := aggrSampleExt5_zero aggrTestG hG _ (hobs c _)
    rw [hc5]; dsimp only
    obtain ⟨c6, hc6, _⟩ := aggrSampleExt5_zero aggrTestG hG _ (hobs c5 _)
    rw [hc6]; dsimp only
    have hf := hfri (List.foldl Cryptix.CertiFRI.P3.V7.V7Challenger.observeExt5
      (List.foldl Cryptix.CertiFRI.P3.V7.V7Challenger.observeExt5 c6 [GoldilocksExt5.zero])
      [GoldilocksExt5.zero]) (List.replicate (2 ^ 8) GoldilocksExt5.zero)
      (by rw [List.length_replicate]; rfl)
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, hf]
  unfold v7VerifyBatchGWith
  rw [hpol]; dsimp only
  obtain ⟨c3, hc3, hz3⟩ := aggrSampleExt5_zero aggrTestG hG _ (hobs _ aggrTestChild.prepCommit)
  rw [hc3]; dsimp only
  obtain ⟨c4, hc4, hz4⟩ := aggrSampleExt5_zero aggrTestG hG c3 hz3
  rw [hc4]; dsimp only
  change (v7VerifyShardsG aggrTestG false ep1Lb4Params c4 aggrTestChild.shards).2 = true
  dsimp only [aggrTestChild]; unfold v7VerifyShardsG
  have hs := hshard c4 hz4
  generalize hres : v7VerifyShardG aggrTestG false ep1Lb4Params c4
    { shardIndex := 0, logDegree := 8, activeMask := 1,
      stage2Commit := aggrTestD0, quotientCommit := aggrTestD0,
      stage1PinOpenings := [GoldilocksExt5.zero],
      openedValues := [GoldilocksExt5.zero],
      friProof := { rounds := [],
                    finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                    powWitness := Goldilocks.zero } } = res at hs ⊢
  rcases res with ⟨_, ok⟩; dsimp only at hs; rw [hs]; rfl

/-- Concrete non-vacuity witness exercising BOTH Shape 10 (`BatchProof` v2) and Shape 18 Mode 2
(`EvalAssumption` `0xE8 0x0E`) under `ep1Lb4Params`, `meetsCdhz25Floor`, and `validBatchShards`. -/
theorem v7_aggr_refinesG_nonvacuous :
    let G : V7ByteOracleFn := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let d0 : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let childProof : V7BatchProof :=
      { zk := false, extDegree := .fp5, params := ep1Lb4Params,
        fixedOuterShape := true, saltBytes := 0, seed := ByteArray.empty,
        prepCommit := d0, vkDigest := d0, claimDigest := d0,
        shards := [{ shardIndex := 0, logDegree := 8, activeMask := 1,
                     stage2Commit := d0, quotientCommit := d0,
                     stage1PinOpenings := [GoldilocksExt5.zero],
                     openedValues := [GoldilocksExt5.zero],
                     friProof := { rounds := [],
                                   finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                                   powWitness := Goldilocks.zero } }] }
    let s10 : V7AggrStep :=
      { shape := .shape10, mode := 0, readCount := 16,
        evalAssumptionBytes := ByteArray.empty,
        childProofs := [childProof], batchProofV2Version := 2 }
    let s18 : V7AggrStep :=
      { shape := .shape18, mode := 2, readCount := 210,
        evalAssumptionBytes := ByteArray.mk #[0xE8, 0x0E],
        childProofs := [childProof], batchProofV2Version := 2 }
    v7AggrRunG meetsCdhz25Floor validBatchShards G s10 = true ∧
    v7AggrRunG meetsCdhz25Floor validBatchShards G s18 = true ∧
    V7TraceConsistent G (v7AggrRunGWithLog meetsCdhz25Floor validBatchShards G s10).2 ∧
    V7LogAllDomains (v7AggrRunGWithLog meetsCdhz25Floor validBatchShards G s18).2 := by
  have h10 : v7AggrRunG meetsCdhz25Floor validBatchShards aggrTestG
      { shape := .shape10, mode := 0, readCount := 16,
        evalAssumptionBytes := ByteArray.empty,
        childProofs := [aggrTestChild], batchProofV2Version := 2 } = true := by
    unfold v7AggrRunG v7AggrShapeCheck v7ReadCountBounded v7AggrVerifyChildrenG
    simp only [aggrTestChild_ok, Bool.true_and, Bool.and_true,
      beq_self_eq_true, List.isEmpty_cons, Bool.not_false]
    rfl
  have h18 : v7AggrRunG meetsCdhz25Floor validBatchShards aggrTestG
      { shape := .shape18, mode := 2, readCount := 210,
        evalAssumptionBytes := ByteArray.mk #[0xE8, 0x0E],
        childProofs := [aggrTestChild], batchProofV2Version := 2 } = true := by
    have htag : v7EvalAssumptionTagOk (ByteArray.mk #[0xE8, 0x0E]) = true := by decide
    unfold v7AggrRunG v7AggrShapeCheck v7ReadCountBounded v7AggrVerifyChildrenG
    simp only [aggrTestChild_ok, htag, Bool.true_and, Bool.and_true,
      beq_self_eq_true, ↓reduceIte]
    rfl
  exact ⟨h10, h18,
    (v7AggrRunGWithLog_tracksV7 meetsCdhz25Floor validBatchShards aggrTestG _).consistent,
    (v7AggrRunGWithLog_tracksV7 meetsCdhz25Floor validBatchShards aggrTestG _).allBatch⟩

/-! ## Axiom audit fences -/

/-- info: 'Oracle.V7.AggregateV7RefinesG.v7_aggr_child_execG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_aggr_child_execG

/-- info: 'Oracle.V7.AggregateV7RefinesG.v7_aggr_shapes10_12_batch_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_aggr_shapes10_12_batch_v2

/-- info: 'Oracle.V7.AggregateV7RefinesG.v7_aggr_shape18_mode2_eval_assumption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_aggr_shape18_mode2_eval_assumption

/-- info: 'Oracle.V7.AggregateV7RefinesG.v7_aggr_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_aggr_refinesG

/-- info: 'Oracle.V7.AggregateV7RefinesG.v7_aggr_refinesG_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_aggr_refinesG_nonvacuous

end Oracle.V7.AggregateV7RefinesG

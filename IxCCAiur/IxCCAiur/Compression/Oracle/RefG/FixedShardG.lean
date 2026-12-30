import IxCCAiur.Compression.Oracle.DerivedObsGFixedExt
import IxCCAiur.Compression.Oracle.DerivedObsGFixedShard
import IxCCAiur.Compression.Oracle.RefG.FixedDispatchG
import IxCCAiur.Compression.Oracle.RefG.CombineG

/-! # Oracle-Parametric Fixed-Key Challenge, Shard, and Interval Refinements (`RefineG.FixedShard`)

Lifts the oracle-reaching fixed-key IxVM-C aggregator challenge verifier
(`FixedIxvmKey::batch_challenges_fixed`), shard verifier (`FixedIxvmKey::verify_shard_fixed`),
and shard-interval verifier (`Aggregation::aggr_verify_range_fixed`) from `ObsFn s.world` to
`Oracle.ObsFnGBridge.ObsFnV6 s.world G` against an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs explicitly throughout, and
discharges `RefineG.FixedDispatch.FixedCalleesG` without callback premises.

## Contents

1. **Log-infix / call-subset helpers and static oracle-freeness drops:**
   - Transfers shared `MultiStarkSource.Aggregate.source` helpers via
     `RefineG.AggrSlice.obsFnG_of_sharedCalls` and drops all `v6IsOracle`-free ones to `ObsFn W`
     using `RefineG.StarkVerifier.drop_sym` (`shardSafeSyms`).
   - Defines `fixedChallengeFns` and `fixedShardFns` for the pure `FixedIxvmKey::*` helpers dropped
     directly from `ObsFnV6 s.world G` to `ObsFn s.world` via
     `Oracle.ObsFnGBridge.obsFnG_toObsFn_of_staticFree_batch`.
2. **Fixed-key batch challenges (`FixedChallenge` lift):**
   - `batch_challenges_fixed_refinesGF` (arbitrary `fuel : Nat`) and its strict `fuel = 64`
     specialization `batch_challenges_fixed_refinesG`, proving `pinsOk = 1`, `byteListLen input = 56`,
     and `CallsLogBase.batchChallengesGWithLog` query-log inclusion when `fuel ≤ 64`.
3. **Fixed-key shard verifier (`FixedShard` lift):**
   - `verify_shard_fixed_refinesGF` (arbitrary `fuel : Nat`) and its strict `fuel = 64`
     specialization `verify_shard_fixed_refinesG`, proving `verifyShardWithFloorGF = { ok := 1, ... }`
     and `CallsLogBase.verifyShardWithFloorGWithLog` query-log inclusion when `fuel ≤ 64`.
4. **Closed `FixedCalleesG` and `FixedDispatchG` wrappers:**
   - `fixedCalleesG` (and `fixedCalleesG_of_programChecks`) instantiating
     `RefineG.FixedDispatch.FixedCalleesG` at `fun cs _ => RefineG.Transcript.SampleBoundG G fuel cs`
     using `RefineG.Combine.verifyBatchAtLeafG` on recursive children.
   - Closed callback-free wrappers `verify_shards_fixed_closedGF`, `verify_batch_fixed_closedGF`,
     `verify_child_fixed_observedGF_closed`, `dispatch_leafG_closed`, and
     `fixed_parent_observedGF_closed`.
5. **Fixed-key shard interval (`FixedInterval` lift):**
   - Oracle-parametric lifts `aggrVerifyRangeWithFloorGF`, `aggrVerifyRangeWithFloorG`, and
     `aggrVerifyRangeWithFloorGWithLog` of `AggregatePure.aggrVerifyRangeWithFloor` (with
     `fuel = 64`, `keyedDigest`, and `TracksV6Queries` bridge lemmas).
   - `aggr_verify_range_fixed_refinesGF` and `aggr_verify_range_fixed_refinesG`.

## Remaining Fixed-Key Modules

Upstream composition modules in `IxCCAiur/Compression/Refine/Aggr/` still on concrete `ObsFn`
(`FixedPair`, `FixedPairRel`, `FixedBinding`, `FixedBindingPrim`, `FixedPreamble`,
`FixedRangeChallenge`, `FixedRangePolicy`, `FixedLeafSlice`, `FixedRangeLeaf`, `FixedRangeTree`,
`FixedRangeRoot`, `FixedRangeExecution`, `FixedRangeEntry`, `FixedJoin`, `FixedReadPins`,
`FixedRootBalance`, `FixedRootClaim`, `FixedVerifiedNode`, `FixedTraversal`,
`FixedTraversalControls`, `FixedTraversalRel`, `FixedTraversalRooted`, `FixedDynamicBridge`,
`FixedChildBridge`, `FixedAssembly`, `FixedParentRisk`, `FixedSamples`, `FixedSamplesRisk`)
are left for subsequent modules.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

namespace RefineG.FixedShard

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure CompressWrapPureG AggregatePure
open WireBridge WireBridge.FixedChild
open Oracle.ObsFnGBridge
open CallsLogBase
open Refine.LenientG
open Refine (Canon natV extV natCast_inj p FieldArgsBounded callBound
  RepBytes RepU64List RepU64ListList RepNatList RepOptIdxList RepOpenedRound RepPrepOpt
  repU64List_mono)
open Refine.ProofDes (headersL proofsL roundL countBound sumSz szProof)
open Refine.Pcs (pinStage1 pinPrep pcsObs PcsWf RepU8List)
open Refine.StarkVerifier
open Refine.Aggr
open RefineG.AggrSlice (ChildObservedGF obsFnG_of_sharedCalls)
open RefineG.FixedDispatch (FixedCalleesG ChildG fixedPolicyFns fixedKeyMirrorCompat
  verify_shards_fixed_refinesGF verify_batch_fixed_refinesGF
  verify_child_fixed_observedGF_of_callees dispatch_leafG fixed_parent_observedGF)
open RefineG.Combine (pcs_fri_verify_closedGF verifyBatchAtLeafG sampleBoundG_tracePredMono)
open RefineG.Transcript (SampleBoundG pinned_fiat_shamir_refinesGF shard_fiat_shamir_refinesGF)

open private RefineG.StarkVerifier.drop_sym RefineG.StarkVerifier.isSafeSym
  from IxCCAiur.Compression.Oracle.RefG.StarkVerifierG

open private Refine.StarkVerifier.len_at Refine.StarkVerifier.isZero_eq_zero
  Refine.StarkVerifier.isZero_eq_one Refine.StarkVerifier.repRound_of_rep_ext
  Refine.StarkVerifier.byteListLen_accsOnto Refine.StarkVerifier.byteListLen_roundOnto_le
  Refine.StarkVerifier.roundBounded_mono
  from IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard

open Refine.StarkVerifier (repRound_of_rep_ext byteListLen_accsOnto byteListLen_roundOnto_le
  roundBounded_mono)

open private Refine.Aggr.FixedShard.roots
  from IxCCAiur.Compression.Refine.Aggr.FixedShard

open private Refine.Aggr.FixedInterval.roots
  from IxCCAiur.Compression.Refine.Aggr.FixedInterval

/-! ## Section 1: Linear-Time Subtrace Tactics and Static Oracle-Freeness Drops -/

private theorem infix_left_self {α : Type} (a b : List α) : a <:+: a ++ b :=
  (List.prefix_append a b).isInfix

private theorem infix_right_self {α : Type} (a b : List α) : b <:+: a ++ b :=
  (List.suffix_append a b).isInfix

private theorem infix_assoc_l {α : Type} {a b c d : List α} (h : a <:+: b ++ (c ++ d)) :
    a <:+: (b ++ c) ++ d := by
  simpa [List.append_assoc] using h

private theorem infix_of_append_right {α : Type} {a b c : List α} (h : a <:+: c) :
    a <:+: b ++ c :=
  h.trans (List.suffix_append b c).isInfix

/-- Prove `a <:+: b` for nested `++` expressions with `a` a leaf subterm of `b` in linear time. -/
local macro "solve_log_infix" : tactic =>
  `(tactic| (
    repeat (first
      | exact List.infix_rfl
      | exact infix_left_self _ _
      | exact infix_right_self _ _
      | refine infix_assoc_l ?_
      | refine infix_of_append_right ?_)
    done))

/-- Prove `a ⊆ b` for nested `++` / `::` call-trace expressions via `simp only`. -/
local macro "solve_call_sub" : tactic =>
  `(tactic| (
    intro _c _hc
    simp only [List.mem_append, List.mem_cons, _hc, true_or, or_true]
    done))

private def shardSafeSyms : List String :=
  [ "UInt32::less_than_fields",
    «Lists::length<[Field; 3]>»,
    "Fields::is_zero",
    «Lists::length<&Lists::Node<&Lists::Node<[Field; 3]>>>»,
    «Lists::length<Field>»,
    "StarkVerifier::assert_bits",
    "StarkVerifier::assert_same_bits",
    "StarkVerifier::assert_same_cap",
    "StarkVerifier::assert_same_u8s",
    "StarkVerifier::assert_log_degrees_ok",
    "StarkVerifier::count_ones",
    "StarkVerifier::pinning_point_ok",
    "StarkVerifier::ext_is_zero",
    "StarkVerifier::claims_acc",
    "StarkVerifier::last_acc",
    "ProofDeserialize::read_proof",
    "Pcs::eg3_add" ]

private theorem shardSafeSyms_ok :
    shardSafeSyms.all RefineG.StarkVerifier.isSafeSym = true := by
  decide +kernel

private theorem drop_sharedG {s : Source F} {G : ByteOracleFn} {roots extra : List String}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : sharedCalls s MultiStarkSource.Aggregate.source (roots ++ extra) = true)
    (mem : name ∈ roots) (hsafe : name ∈ shardSafeSyms)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  RefineG.StarkVerifier.drop_sym
    (obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob)
    (List.all_eq_true.mp shardSafeSyms_ok name hsafe)

/-- The three pure fixed-key helpers called by `FixedIxvmKey::batch_challenges_fixed`. -/
def fixedChallengeFns : List String :=
  [ "FixedIxvmKey::assert_batch_pins_shape_fixed",
    "FixedIxvmKey::fixed_tlimbs",
    "FixedIxvmKey::fixed_prep_cap" ]

/-- The four pure fixed-key helpers called by `FixedIxvmKey::verify_shard_fixed` whose refinement
theorems consume `ObsFn s.world`. -/
def fixedShardFns : List String :=
  [ "FixedIxvmKey::select_active_fixed",
    "FixedIxvmKey::split_shard_pins_fixed",
    "FixedIxvmKey::fixed_prep_cap",
    "FixedIxvmKey::ood_loop_fixed" ]

private theorem drop_fixedG {s : Source F} {G : ByteOracleFn} {names : List String}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hfree : fnsFreeOfV6 s names = true) (hmem : name ∈ names)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFn s.world name args h r h' cs :=
  (obsFnG_toObsFn_of_staticFree_batch hfree hmem ob).1

/-- Prove membership in a constant `List String` without invoking `decide`. -/
local macro "solve_mem" : tactic =>
  `(tactic| (
    first
    | unfold shardSafeSyms
    | unfold fixedChallengeFns
    | unfold fixedShardFns
    | unfold Refine.Aggr.FixedShard.roots
    | unfold Refine.Aggr.FixedInterval.roots
    | skip
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    done))

/-! ## Section 2: Fixed-Key Batch Challenges (`FixedChallenge` Lift) -/

/-- Oracle-parametric lenient refinement of `FixedIxvmKey::batch_challenges_fixed` against
`Refine.LenientG.batchChallengesGF G fuel`, proving `pinsOk = 1`, `byteListLen input = 56`,
and `CallsLogBase.batchChallengesGWithLog` query-log inclusion when `fuel ≤ 64`. -/
theorem batch_challenges_fixed_refinesGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {tbl : FlatIxvmTables} {S : SysKey}
    {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {hv mv nv zv lv fv iv : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (chOk : FixedChallenge.check s = true)
    (limbsOk : FixedLimbs.check s S.transcriptLimbs = true)
    (prepOk : FixedPrep.check s (optCommitCap S.prepCommit) = true)
    (loopOk : FixedPinLoop.check s S.circuits = true)
    (rowsOk : FixedPinRows.check s tbl S.circuits S.prepIndices = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (hpin : S.params.pinning = 1) (hSok : SysOk S)
    (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, Refine.StarkVerifier.HeaderOk hd)
    (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (wfN : Refine.ProofDes.OpenedRoundWf countBound N)
    (hHr : Refine.RepShardHeaderList h H hv)
    (hMr : Refine.RepBatchMessageList h M mv)
    (hNr : Refine.RepOpenedRound h N nv)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::batch_challenges_fixed"
      [hv, mv, nv] h (.tuple [zv, lv, fv, iv]) h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsamp : SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (batchChallengesGF G fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
      pinsOk S.circuits S.prepIndices H N = 1 ∧
      RepExt h' (batchChallengesGF G fuel S H M N).z0 zv ∧
      RepExt h' (batchChallengesGF G fuel S H M N).lch lv ∧
      RepExt h' (batchChallengesGF G fuel S H M N).fch fv ∧
      RepBytes h' (batchChallengesGF G fuel S H M N).input iv ∧
      (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log) := by
  obtain ⟨code, shared⟩ := Bool.and_eq_true_iff.mp chOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, csFs, lgFs, shape, rfl, tl, prep, fs, trace, hlog⟩ :=
    Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::batch_challenges_fixed».obsG
      (FixedLimbs.literal limbsOk) (FixedDispatch.lookup_of_match code) rfl ob
  have shape0 := drop_fixedG chFree (by solve_mem) shape
  have tl0 := drop_fixedG chFree (by solve_mem) tl
  have prep0 := drop_fixedG chFree (by solve_mem) prep
  have ph := repHeaders_of_rep hHr
  have pn := repRound_iff_rep.2 hNr
  have one : FixedPinLoop.Shard s S.circuits S.prepIndices :=
    fun a n w sh => FixedPinRows.result rowsOk a n w sh
  have hpo : pinsOk S.circuits S.prepIndices H N = 1 :=
    (FixedPinLoop.result loopOk one ph pn wfN shape0).2.2
  have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
  have x := (shape0.heap_extends.trans tl0.heap_extends).trans prep0.heap_extends
  have moved := obsFnG_of_sharedCalls shared List.mem_cons_self fs
  have hsubFs : csFs ⊆ cs := by rw [trace]; solve_call_sub
  have hinfFs : lgFs <:+: log := by rw [hlog]; solve_log_infix
  obtain ⟨xFs, hok, h56, ⟨z', l', f', i', eq, hz, hl, hf, hi⟩, hFsLog⟩ :=
    pinned_fiat_shamir_refinesGF
      (repU64List_mono prep0.heap_extends (FixedLimbs.result limbsOk tl0).2)
      (FixedPrep.result prepOk prep0)
      (repHeaders_mono x ph) (repMessages_mono x (repMessages_iff_rep.2 hMr))
      (repRound_mono x pn) hHok (by omega) hMok hBinp hPinInp
      (hb.mono hsubFs) (hsamp.mono hsubFs) moved
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have hbc : batchChallengesGF G fuel S H M N =
      pinnedFiatShamirGF G fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
    simp [batchChallengesGF, hpin, hpo]
  rw [hbc]
  refine ⟨x.trans xFs, hok, h56, hpo, hz, hl, hf, hi, fun _ e he => ?_⟩
  unfold batchChallengesGWithLog at he
  simp only [hpin, hpo, beq_iff_eq, ↓reduceIte, Nat.one_ne_zero] at he
  exact hinfFs.subset (hFsLog e he)

/-- Strict `fuel = 64` specialization of `batch_challenges_fixed_refinesGF` targeting
`CompressWrapPureG.batchChallengesG G`. -/
theorem batch_challenges_fixed_refinesG {s : Source F} {G : ByteOracleFn}
    {tbl : FlatIxvmTables} {S : SysKey}
    {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {hv mv nv zv lv fv iv : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (chOk : FixedChallenge.check s = true)
    (limbsOk : FixedLimbs.check s S.transcriptLimbs = true)
    (prepOk : FixedPrep.check s (optCommitCap S.prepCommit) = true)
    (loopOk : FixedPinLoop.check s S.circuits = true)
    (rowsOk : FixedPinRows.check s tbl S.circuits S.prepIndices = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (hpin : S.params.pinning = 1) (hSok : SysOk S)
    (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, Refine.StarkVerifier.HeaderOk hd)
    (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (wfN : Refine.ProofDes.OpenedRoundWf countBound N)
    (hHr : Refine.RepShardHeaderList h H hv)
    (hMr : Refine.RepBatchMessageList h M mv)
    (hNr : Refine.RepOpenedRound h N nv)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::batch_challenges_fixed"
      [hv, mv, nv] h (.tuple [zv, lv, fv, iv]) h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsamp : SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧
      (batchChallengesG G S H M N).ok = 1 ∧
      byteListLen (batchChallengesG G S H M N).input = 56 ∧
      pinsOk S.circuits S.prepIndices H N = 1 ∧
      RepExt h' (batchChallengesG G S H M N).z0 zv ∧
      RepExt h' (batchChallengesG G S H M N).lch lv ∧
      RepExt h' (batchChallengesG G S H M N).fch fv ∧
      RepBytes h' (batchChallengesG G S H M N).input iv ∧
      ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log := by
  obtain ⟨ext, hok, h56, hpo, hz, hl, hf, hi, hlg⟩ :=
    batch_challenges_fixed_refinesGF chOk limbsOk prepOk loopOk rowsOk chFree hpin hSok
      hHlen hHok hMok hBinp wfN hHr hMr hNr ob hb hsamp
  rw [← batchChallengesGF_64 G]
  exact ⟨ext, hok, h56, hpo, hz, hl, hf, hi, hlg (Nat.le_refl 64)⟩

/-! ## Section 3: Fixed-Key Shard Verifier (`FixedShard` Lift) -/

private theorem sysCircuitListLen_eq_toL (C : SysCircuitList) :
    sysCircuitListLen C = C.toL.length := by
  induction C with
  | nil => rfl
  | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega

private theorem ud_segG {G : ByteOracleFn} {lb : Nat} (hlb : Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (seg : Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::verify_shard_fixed».SegG_bkcbjuvi
      v6IsOracle (V6OracleRel G)
      a1 a2 a3 a4 a5 a6 (natV lb) a7 a8 a9 a10 a11 a12 a13 a14 h r h' cs log) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases seg with
  | n1 e hr hh hc _ =>
    have := arm 1 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n2 _ e hr hh hc _ =>
    have := arm 2 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n3 _ _ e hr hh hc _ =>
    have := arm 3 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n4 _ _ _ e hr hh hc _ =>
    have := arm 4 (by omega) (by simpa using e)
    subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩

set_option maxHeartbeats 8000000 in
/-- Oracle-parametric lenient refinement of `FixedIxvmKey::verify_shard_fixed` against
`Refine.LenientG.verifyShardWithFloorGF G fuel 1`, proving
`CallsLogBase.verifyShardWithFloorGWithLog` query-log inclusion when `fuel ≤ 64`. -/
theorem verify_shard_fixed_refinesGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {tbl : FlatIxvmTables} {S : SysKey}
    {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_shard_fixed"
      [hv, natV shard, qv, iv, zv, lv, fv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h'
        (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log) := by
  have extAll := obsFnG_v6_heap_extends ob
  simp only [FixedShard.check, Bool.and_eq_true, beq_iff_eq, and_assoc] at shardOk
  obtain ⟨code, literals, pin, selectOk, splitOk, prepOk, transfer⟩ := shardOk
  have ood : FixedShard.Ood s S := FixedVerifier.ood oodOk
  obtain ⟨v1, m1, cs1, _, v2, m2, cs2, _, v3, m3, cs3, _, v4, m4, cs4, _, v5, m5, cs5, _,
    v6, m6, cs6, _,
    vpkn, xtn, ved, m7, cs7, _, vt7, m8, cs8, _, vcres, xmfn, yfdn, vfix, xcgi, vqdc,
    m9, cs9, _,
    vxha, xnbb, ydau, vblo, m10, cs10, _,
    xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, _, vszk, m12, cs12, _,
    vNc, m13, cs13, _, vNc0, m14, cs14, _, vLs1, m15, cs15, _, vLs2, m16, cs16, _,
    vLq, m17, cs17, _,
    vAb, m18, cs18, _, vZact, m19, cs19, _, vSub1, xLa, m21, csLa, _,
    m23, cs23, _, vAc, vAp, vZac, m24, cs24, _, vSub2, m25, xLac, yLacc, m26, csLac, _, csLacc, _,
    xS1c, xS2c, xQc, vSb, m27, cs27, _, vSc, m28, cs28, _, vSu, m29, cs29, _, vLdok, m30, cs30, _,
    vCo, vLld, m31, cs31, _, m32, cs32, _, vPt, mPt, csPt, _, mSplit, csSplit, _, xFp, xMp,
    vPcap, m33, cs33, _, vPm, m34, cs34, _, m35, cs35, lgSfs,
    xAlpha, xZeta, xPzi, vZ0, m36, cs36, _, vAcc0, m37, cs37, _,
    vQd, mQd, csQd, _, vPow2, mPow2, csPow2, _,
    vOod, m38, cs38, _, vPcs, m40, cs40, lgPcs, cs41, _,
    hch0, hlf0, hmla1, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    hlb2, l9, e9, hqpb20, hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, opSub1, evZ1, hZ1, evAc, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPt, hPt, evSplit, evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc,
    evPow2, evQdOk, hQdOk,
    evOod, evPcs, hPcs1, evLast, hcl, hlog⟩ :=
    Refine.Aggr.FixedExtG.Paths.«FixedIxvmKey::verify_shard_fixed».obsG
      literals (FixedDispatch.lookup_of_match code) rfl ob
  -- Transfer and drop shared oracle-free helpers; keep `evSfs` and `evPcs` as `ObsFnV6 W G`.
  have l1 := drop_sharedG transfer (by solve_mem) (by solve_mem) l1
  have l2 := drop_sharedG transfer (by solve_mem) (by solve_mem) l2
  have l3 := drop_sharedG transfer (by solve_mem) (by solve_mem) l3
  have l4 := drop_sharedG transfer (by solve_mem) (by solve_mem) l4
  have l5 := drop_sharedG transfer (by solve_mem) (by solve_mem) l5
  have l6 := drop_sharedG transfer (by solve_mem) (by solve_mem) l6
  have l7 := drop_sharedG transfer (by solve_mem) (by solve_mem) l7
  have l8 := drop_sharedG transfer (by solve_mem) (by solve_mem) l8
  have l9 := drop_sharedG transfer (by solve_mem) (by solve_mem) l9
  have evLacc := drop_sharedG transfer (by solve_mem) (by solve_mem) evLacc
  have evNc0 := drop_sharedG transfer (by solve_mem) (by solve_mem) evNc0
  have evLs1 := drop_sharedG transfer (by solve_mem) (by solve_mem) evLs1
  have evLs2 := drop_sharedG transfer (by solve_mem) (by solve_mem) evLs2
  have evLq := drop_sharedG transfer (by solve_mem) (by solve_mem) evLq
  have evAb := drop_sharedG transfer (by solve_mem) (by solve_mem) evAb
  have evLa := drop_sharedG transfer (by solve_mem) (by solve_mem) evLa
  have evZ1 := drop_sharedG transfer (by solve_mem) (by solve_mem) evZ1
  have evLac := drop_sharedG transfer (by solve_mem) (by solve_mem) evLac
  have evLacc2 := drop_sharedG transfer (by solve_mem) (by solve_mem) evLacc2
  have evZ2 := drop_sharedG transfer (by solve_mem) (by solve_mem) evZ2
  have evSb := drop_sharedG transfer (by solve_mem) (by solve_mem) evSb
  have evSc := drop_sharedG transfer (by solve_mem) (by solve_mem) evSc
  have evSu := drop_sharedG transfer (by solve_mem) (by solve_mem) evSu
  have evLdok := drop_sharedG transfer (by solve_mem) (by solve_mem) evLdok
  have evCo := drop_sharedG transfer (by solve_mem) (by solve_mem) evCo
  have evLld := drop_sharedG transfer (by solve_mem) (by solve_mem) evLld
  have evPt := drop_sharedG transfer (by solve_mem) (by solve_mem) evPt
  have evZeta0 := drop_sharedG transfer (by solve_mem) (by solve_mem) evZeta0
  have evClAcc := drop_sharedG transfer (by solve_mem) (by solve_mem) evClAcc
  have evLast := drop_sharedG transfer (by solve_mem) (by solve_mem) evLast
  have evSfsW := obsFnG_of_sharedCalls transfer (List.mem_append_left _ (by solve_mem)) evSfs
  have evPcsW := obsFnG_of_sharedCalls transfer (List.mem_append_left _ (by solve_mem)) evPcs
  -- Drop pure `FixedIxvmKey::*` helpers to `ObsFn s.world`.
  have evAc0 := drop_fixedG shardFree (by solve_mem) evAc
  have evSplit0 := drop_fixedG shardFree (by solve_mem) evSplit
  have evPcap0 := drop_fixedG shardFree (by solve_mem) evPcap
  have evOod0 := drop_fixedG shardFree (by solve_mem) evOod
  -- Extract call-subset and log-infix witnesses for the two oracle-reaching callees early.
  have hsubSfs : cs35 ⊆ cs := by rw [hcl]; solve_call_sub
  have hsubPcs : cs40 ⊆ cs := by rw [hcl]; solve_call_sub
  have hinfSfs : lgSfs <:+: log := by rw [hlog]; solve_log_infix
  have hinfPcs : lgPcs <:+: log := by rw [hlog]; solve_log_infix
  -- Unpack header and proof representations.
  obtain ⟨haH, hcH, hlH, hclH, hHdv, hHactR, hHcapR, hHldsR, hHclR⟩ := hHd
  rw [hHdv] at hhdEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hhdEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdEq
  obtain ⟨aP, cP, iP, lP, fP, qoP, poP, s1P, s2P, hQv, hPactR, hPcomR, hPaccR, hPldsR,
    hPfriR, hPqR, hPpoR, hPs1R, hPs2R⟩ := hQ
  rw [hQv] at hprEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hprEq
  obtain ⟨rfl, hcPeq, rfl, rfl, hfPeq, rfl, rfl, rfl, rfl⟩ := hprEq
  obtain ⟨s1cV, s2cV, qcV, hComPv, hS1cR, hS2cR, hQcR⟩ := hPcomR
  rw [hComPv] at hcPeq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hcPeq
  obtain ⟨rfl, rfl, rfl⟩ := hcPeq
  -- Unpack key checks.
  have clb : Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin : Canon S.params.pinning := canon_of_lt (by have := hSok.pinning_lt; omega)
  have hChEq : S.params.capHeight = 0 :=
    natCast_inj cch (by simp [Canon, p]) (by simpa using Value.field.inj hch0)
  have hLfEq : S.params.logFinalPolyLen = 0 :=
    natCast_inj clf (by simp [Canon, p]) (by simpa using Value.field.inj hlf0)
  have hMlaEq : S.params.maxLogArity = 1 :=
    natCast_inj cmla (by simp [Canon, p]) (by simpa using Value.field.inj hmla1)
  obtain ⟨-, hUdEq, hm7, -⟩ := ud_segG clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp l1 e1 l2 e2 l3 e3 l4 e4 l5 e5
    m1op m2op l6 e6 hUdEq m3op m4op m5op l7 e7 m6op m7op m8op m9op m10op l8 e8
  subst m9
  have hLb2 : S.params.logBlowup = 2 :=
    natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)
  have hQp20 : S.params.queryPowBits = 20 :=
    natCast_inj cqp (canon_of_lt (by omega)) (by simpa using Value.field.inj hqpb20)
  rw [vsk_natV_lit 127] at l9
  obtain ⟨hNq127, -, hm10⟩ := vsk_lt cnq (by rw [p_eq]; omega) l9 e9
  subst m10
  have hInnerPreset : isInnerProvedPreset S.params = true := by
    have hnq128 : 128 ≤ S.params.numQueries := by omega
    have hcp32 : S.params.commitPowBits ≤ 32 := by have := hKf.cp_le; omega
    simp [isInnerProvedPreset, hChEq, hLb2, hLfEq, hMlaEq, hQp20, hnq128, hcp32]
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson (by split_ifs <;> simp [hInnerPreset])
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ _ ob' _ _ hh _ _ => rw [hh]; exact obsFnG_v6_heap_extends ob'
    | other _ _ hh _ _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- Unpack Wf components.
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  -- Lengths: accs, stage1, stage2, qOpened.
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hm13, hVnc⟩ := Refine.StarkVerifier.len_at (t := Refine.extTy) (by decide +kernel)
    hAccR12 evLacc
  subst m13
  rw [hVnc] at evNc0 hLs1 hLs2 hLq evPcsW
  rw [hNc0] at evNc0
  obtain ⟨hNcNe0, hm14⟩ := Refine.StarkVerifier.isZero_eq_zero evNc0
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by
    rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]
    intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hm15, hLs1Eq⟩ := Refine.StarkVerifier.len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs1R)) evLs1
  subst m15
  obtain ⟨hm16, hLs2Eq⟩ := Refine.StarkVerifier.len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs2R)) evLs2
  subst m16
  obtain ⟨hm17, hLqEq⟩ := Refine.StarkVerifier.len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPqR)) evLq
  subst m17
  have hpB : countBound < p := by decide
  have hS1Len : openedRoundLen q.stage1Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs1.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs1Eq.symm.trans hLs1))
  have hS2Len : openedRoundLen q.stage2Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs2.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs2Eq.symm.trans hLs2))
  have hQLen : openedRoundLen q.quotientOpened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPq.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLqEq.symm.trans hLq))
  -- assert_bits, active.length = circuits.length, select_active_fixed.
  obtain ⟨hm18, -, hBits1⟩ := assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR) evAb
  subst m18
  obtain ⟨hm21, hLaEq⟩ := Refine.StarkVerifier.len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e12 hPactR) evLa
  subst m21; subst hLaEq
  rw [sysCircuitListLen_eq_toL] at opSub1
  rw [sub_field] at opSub1; cases opSub1
  rw [hZ1] at evZ1
  obtain ⟨hSub1z, hm19⟩ := Refine.StarkVerifier.isZero_eq_one evZ1
  subst m19
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hActLenEq : q.active.toL.length = S.circuits.toL.length :=
    natCast_inj (lt_trans wfPact.1 hpB) (canon_of_lt (by omega)) (sub_eq_zero.mp hSub1z)
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', hActLenEq, sysCircuitListLen_eq_toL]
  obtain ⟨hAcOk, hApOk, ids, hAcR23, hApR, rel⟩ :=
    FixedActive.result selectOk (Refine.repNatList_mono e12 hPactR) evAc0
  have e23 := e12.trans evAc0.heap_extends
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    repOptIdxs_iff_rep.1 hApR
  -- acirc.length = accs.length.
  obtain ⟨hm26, hLacEq⟩ := Refine.StarkVerifier.len_at (t := .field) (by decide +kernel) hAcR23 evLac
  subst m26; subst hLacEq
  obtain ⟨hm25, hLaccEq⟩ := Refine.StarkVerifier.len_at (t := Refine.extTy) (by decide +kernel)
    (Refine.repExtList_mono e23 hPaccR) evLacc2
  subst m25; subst hLaccEq
  rw [sub_field] at opSub2; cases opSub2
  rw [hZ2] at evZ2
  obtain ⟨hSub2z, hm24⟩ := Refine.StarkVerifier.isZero_eq_one evZ2
  subst m24
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  rw [WireBridge.LRel.length_eq rel] at hSub2z
  have hAcLenEq : (selectActiveCircuits S.circuits q.active).circuits.toL.length =
      q.intermediateAccs.toL.length :=
    natCast_inj (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB) (sub_eq_zero.mp hSub2z)
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [sysCircuitListLen_eq_toL, hAcLenEq, extGlListLen_toL', extsL_toL]
  -- assert_same_bits, assert_same_cap, assert_same_u8s, assert_log_degrees_ok, count_ones.
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR) evSb
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR)) evSc
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR) evSu
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR) evLdok
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR) evCo
  subst m31; subst hCoVal
  obtain ⟨hm32, hLldVal⟩ := Refine.StarkVerifier.len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e23 hPldsR) evLld
  subst m32; subst hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  -- Pinning point, split_shard_pins_fixed, fixed_prep_cap, prep match segment.
  have hLdsU8 : RepU8List m23 q.logDegrees lP :=
    ⟨Refine.repNatList_mono e23 hPldsR, wfPlds.2⟩
  obtain ⟨xPt, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e23 hZ0) hLdsU8
    hSok.1 evPt
  obtain ⟨hSpOk, main, fixed⟩ := FixedSplit.result splitOk
    (Refine.repNatList_mono xPt hAcR23) (repOptIdxs_mono xPt hApR) rel
    (Refine.repExtListList_mono (e23.trans xPt) hPins) wfPins evSplit0
  have hPcapR := FixedPrep.merkle prepOk evPcap0
  have xCap := evPcap0.heap_extends
  have x33 := xPt.trans (evSplit0.heap_extends.trans xCap)
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | n0 hc hpo _ hh _ _ =>
      cases hSc : S.prepCommit with
      | someCommit _ => simp [hSc, FixedShardPath.flag] at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | other hc _ hpo _ hh _ _ =>
      cases hSc : S.prepCommit with
      | noCommit => simp [hSc, FixedShardPath.flag] at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- shard_fiat_shamir.
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, byteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨x35, hSfsOk, hPzi32, ⟨vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩, hSfsLog⟩ :=
    shard_fiat_shamir_refinesGF (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      (repExtList_iff_rep.2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hsamp.mono hsubSfs) evSfsW
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  -- ext_is_zero zeta = 0.
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR evZeta0
  have hZetaNz : extIsZero (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  -- claims_acc.
  obtain ⟨hLv, hLchOk⟩ := repExt_iff_rep.2 hLch
  obtain ⟨hFv, hFchOk⟩ := repExt_iff_rep.2 hFch
  subst lv; subst fv
  have hZeroV : (Value.tuple [Value.field 0, Value.field 0, Value.field 0] : SourceValue F) =
      extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAcc
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR) evClAcc
  subst m37; subst vAcc0
  have xQd : Heap.Extends m36 mQd :=
    (obsFnG_v6_heap_extends evPow2).trans (obsFnG_v6_heap_extends evQdOk)
  have e36q := e36.trans xQd
  -- ood_loop_fixed.
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  have hOodOk := ood rel
    (Refine.repNatList_mono (x33.trans (x35.trans (x36.trans xQd))) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans xQd))) hApR23)
    (Refine.repNatList_mono e36q hPldsR)
    (Refine.repExtList_mono e36q hPaccR)
    (Refine.repOpenedRound_mono e36q hPs1R)
    (Refine.repOpenedRound_mono e36q hPs2R)
    (Refine.repPrepOpt_mono e36q hPpoR)
    (Refine.repOpenedRound_mono e36q hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    (repExt_iff_rep.1 (repExt_mono (x36.trans xQd) hAlphaR))
    (repExt_iff_rep.1 (repExt_mono (x36.trans xQd) hZetaR))
    hOodAc hShort evOod0
  have x38 : Heap.Extends m36 m38 := xQd.trans evOod0.heap_extends
  have e38 := e36.trans x38
  -- Extract round bounds from oodLoop = 1.
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  let mp := (splitPins (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins).mains
  let fp := (splitPins (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins).fixeds
  have tail := xCap.trans (x35.trans (x36.trans x38))
  have hMpR := Refine.repExtListList_mono tail main
  have hFpR := Refine.repExtListList_mono tail fixed
  have hPinWf := splitPins_wf_and_bounds _ _ _ wfPins hPinsSmall hSpOk
  -- Build PcsWf and byteListLen < 2^60 for pcs_fri_verify_closedGF.
  have hNumCirc : q.intermediateAccs.toL.length = natListLen q.logDegrees := by
    rw [← hCoEqLds, ← selectActiveCircuits_len S.circuits q.active hBits1 hAcOk, hAcLenEq',
      extGlListLen_toL', extsL_toL]
  have hNumCirc28 : q.intermediateAccs.toL.length < 2 ^ 28 := by omega
  have hS1Pin : Refine.ProofDes.OpenedRoundWf countBound (pinStage1 S.params.pinning q.stage1Opened mp) ∧
      RoundBounded (2 ^ 16) 3 (2 ^ 17) (pinStage1 S.params.pinning q.stage1Opened mp) := by
    unfold pinStage1
    simp only [pin, ↓reduceIte]
    obtain ⟨hMw, -, hM17, -⟩ := hPinWf
    exact appendPinRows_wf_and_bounds q.stage1Opened mp (2 ^ 16) wfPs1
      (roundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
  have hPoPin : Refine.ProofDes.PrepWf countBound (pinPrep S.params.pinning q.preprocessedOpened fp) ∧
      ∀ rd, pinPrep S.params.pinning q.preprocessedOpened fp = .somePreprocessed rd →
        RoundBounded (2 ^ 16) 3 (2 ^ 17) rd := by
    unfold pinPrep
    simp only [pin, ↓reduceIte]
    cases hPpo : q.preprocessedOpened with
    | noPreprocessed => exact ⟨trivial, fun _ hc => by cases hc⟩
    | somePreprocessed rd0 =>
      rw [hPpo] at wfPpo
      obtain ⟨-, hFw, -, hF17⟩ := hPinWf
      obtain ⟨hwf', hb'⟩ := appendPinRows_wf_and_bounds rd0 fp (2 ^ 16) wfPpo
        (roundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
      exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
  have hPcsWf : PcsWf (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
      (pinPrep S.params.pinning q.preprocessedOpened fp) q.openingProof q.logDegrees :=
    ⟨hS1Pin.1, wfPs2, wfPq, hPoPin.1, wfPfri, wfPlds⟩
  have hObsLt : byteListLen (byteListAppend
      (shardFiatShamirGF G fuel inp shard q.commitments.stage2 q.commitments.quotient
        q.intermediateAccs).postZetaInput
      (pcsObs (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
        (pinPrep S.params.pinning q.preprocessedOpened fp))) < 2 ^ 60 := by
    rw [CompressWrapSpec.byteListLen_append, hPzi32]
    unfold pcsObs
    have hLpo : byteListLen (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil) ≤
        24 * (2 ^ 16) * 3 * (2 ^ 17) := by
      cases hEq : pinPrep S.params.pinning q.preprocessedOpened fp with
      | noPreprocessed => simp [prepOnto]
      | somePreprocessed rd =>
        have h' := byteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h' ⊢
        exact h'
    have hLq' := byteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2' := byteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1' := byteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened
          (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  -- Invoke pcs_fri_verify_closedGF.
  obtain ⟨hZv, hZ0Ok⟩ := repExt_iff_rep.2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m38 (shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    repExt_iff_rep.1 (repExt_mono (x36.trans x38) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcsW
  have hFri39 : Refine.RepFriProof m38 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e38 hPfriR
  have pv : (Value.field 1 : SourceValue F) = natV S.params.pinning := by simp [natV, pin]
  rw [pv] at evPcsW
  obtain ⟨x40, _, hPinsFit, hPcsOkFn⟩ := pcs_fri_verify_closedGF
    (RepBytes.mono (x36.trans x38) hPziR)
    (Refine.repOpenedRound_mono e38 hPs1R)
    (Refine.repOpenedRound_mono e38 hPs2R)
    (Refine.repOpenedRound_mono e38 hPqR)
    (Refine.repPrepOpt_mono e38 hPpoR)
    hFri39
    (Refine.repMerkleCap_mono e38 hS1cR)
    (Refine.repMerkleCap_mono e38 hS2cR)
    (Refine.repMerkleCap_mono e38 hQcR)
    (Refine.repMerkleCap_mono (x35.trans (x36.trans x38)) hPcapR)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans x38))) hApR23)
    ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
    hZetaOk hZ0Ok hMpR hFpR hNumCirc hNumCirc28
    (by have := hSok.1; omega) cnq (by have := hKf.cp_le; omega) (by have := hKf.qp_le; omega)
    cpin hPcsWf hObsLt (hb.mono hsubPcs) (hsamp.mono hsubPcs) evPcsW
  obtain ⟨hPcsOk, hPcsLogFn⟩ := hPcsOkFn hPcs1
  -- last_acc.
  have e40 := e38.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    (repExtList_iff_rep.2 (Refine.repExtList_mono e40 hPaccR)) evLast
  -- Assemble verifyShardWithFloorGF and verifyShardWithFloorGWithLog.
  have hPoEq : pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
      (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened =
      { ok := 1
        stage1 := pinStage1 S.params.pinning q.stage1Opened mp
        prepOpt := pinPrep S.params.pinning q.preprocessedOpened fp } := by
    rw [pin]
    exact pinnedOpenings_pinned hPptOk hSpOk (hPinsFit pin)
  have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
  have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
  have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
  have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
  have hShardEq : verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorGF
    simp only [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, mp, fp, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2]
  rw [hShardEq]
  refine ⟨extAll, rfl, by rw [hm41]; exact repExt_iff_rep.1 hLastR, ?_⟩
  intro hle e he
  have hFsEq : shardFiatShamirG G inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs =
      shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs :=
    shardFiatShamirGF_64 G ▸ shardFiatShamirGF_mono hle (by omega)
  have hFsFst : (shardFiatShamirGWithLog G inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).1 =
      shardFiatShamirGF G fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs :=
    ((shardFiatShamirGWithLog_tracks inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).val_eq G).trans hFsEq
  unfold verifyShardWithFloorGWithLog at he
  simp [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
    hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
    hLdOk, hCoEqLds, hClAccOk, hPoEq] at he
  rw [ite_eq_right] at he
  swap
  · intro hbad
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2] at hbad
  rcases (mem_logBind_snd _ _ _).mp he with he | he
  · exact hinfSfs.subset (hSfsLog e he)
  · rw [hFsFst] at he
    simp only [hSfsOk, hZetaNz, hOodOk, Nat.one_ne_zero, Nat.zero_ne_one, or_self,
      ↓reduceIte, mem_logMap_snd] at he
    exact hinfPcs.subset ((hPcsLogFn hle).2 e he)

/-- Strict `fuel = 64` specialization of `verify_shard_fixed_refinesGF` targeting
`CompressWrapPureG.verifyShardWithFloorG G 1`. -/
theorem verify_shard_fixed_refinesG {s : Source F} {G : ByteOracleFn}
    {tbl : FlatIxvmTables} {S : SysKey}
    {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_shard_fixed"
      [hv, natV shard, qv, iv, zv, lv, fv, nv] h r h' cs log)
    (hb : Bounded cs) (hsamp : SampleBoundG G 64 cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h'
        (verifyShardWithFloorG G 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
      ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log := by
  obtain ⟨ext, hok, hrep, hlg⟩ := verify_shard_fixed_refinesGF shardOk oodOk shardFree hSok hOod
    hS2w hHd hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp
  rw [← verifyShardWithFloorGF_64 G]
  exact ⟨ext, hok, hrep, hlg (Nat.le_refl 64)⟩

/-! ## Section 4: Callback-Free `FixedCalleesG` and Closed `FixedDispatchG` Wrappers -/

/-- Callback-free instantiation of `RefineG.FixedDispatch.FixedCalleesG` at
`fun cs _ => RefineG.Transcript.SampleBoundG G fuel cs`, taking only static source/table checks
and `v6IsOracle`-freeness of `fixedChallengeFns` and `fixedShardFns`. -/
theorem fixedCalleesG {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {tbl : FlatIxvmTables} {S : SysKey}
    (chOk : FixedChallenge.check s = true)
    (limbsOk : FixedLimbs.check s S.transcriptLimbs = true)
    (loopOk : FixedPinLoop.check s S.circuits = true)
    (rowsOk : FixedPinRows.check s tbl S.circuits S.prepIndices = true)
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) :
    FixedCalleesG s G fuel S (fun cs _ => SampleBoundG G fuel cs) where
  verify_shard_fixedG hHd _ hShard hQ wfQ hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall
      ob hb hsamp :=
    (verify_shard_fixed_refinesGF shardOk oodOk shardFree hSok hOod hS2w hHd hShard hQ wfQ
      hInp hInpLen hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp).2
  batch_challenges_fixedG hHlen _ hHok hMok hBinp wfN hHr hMr hNr ob hb hsamp := by
    have hs := shardOk
    simp only [FixedShard.check, Bool.and_eq_true, beq_iff_eq, and_assoc] at hs
    exact (batch_challenges_fixed_refinesGF chOk limbsOk hs.2.2.2.2.2.1 loopOk rowsOk chFree
      hs.2.2.1 hSok hHlen hHok hMok hBinp wfN hHr hMr hNr ob hb hsamp).2
  verify_batch_atG := verifyBatchAtLeafG G fuel

/-- Instantiate `RefineG.FixedDispatch.FixedCalleesG` for `sys kb` directly from the combined
static program check `Refine.Aggr.FixedVerifier.programChecks s kb tbl = true`. -/
theorem fixedCalleesG_of_programChecks {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true) :
    FixedCalleesG s G fuel (sys kb) (fun cs _ => SampleBoundG G fuel cs) := by
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks, FixedExecution.check,
    Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨hk, _⟩, _⟩, ⟨⟨⟨⟨⟨chOk, limbsOk⟩, _⟩, loopOk⟩, rowsOk⟩, _⟩⟩, shardOk⟩, oodOk⟩ := checks
  obtain ⟨hSok, hOod, hS2w, -⟩ := readSystem_extra_ok hk
  exact fixedCalleesG chOk limbsOk loopOk rowsOk shardOk oodOk chFree shardFree hSok hOod hS2w

/-- Callback-free oracle-parametric lenient refinement of `FixedIxvmKey::verify_shards_fixed`. -/
theorem verify_shards_fixed_closedGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {tbl : FlatIxvmTables} {S : SysKey}
    (execOk : FixedExecution.check s tbl S = true)
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    {H : ShardHeaderList} {Prf : ShardProofList} {N : OpenedRound} {i : Nat}
    {inp : ByteList} {z0 lch fch acc : ExtGl}
    {h t : Heap F} {hv pv nv iv zv lv fv av out : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (cap : i + (headersL H).length ≤ 65536)
    (hh : Refine.RepShardHeaderList h H hv)
    (wh : ∀ hd ∈ headersL H, Refine.ProofDes.ShardHeaderWf countBound hd)
    (hp : Refine.RepProofList h Prf pv)
    (wp : ∀ q ∈ proofsL Prf, Refine.ProofDes.ShardProofWf countBound q)
    (hn : RepRound h N nv)
    (wn : ∀ pins ∈ roundL N, Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : ∀ pins ∈ roundL N,
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hz : RepExt h z0 zv) (hl : RepExt h lch lv) (hf : RepExt h fch fv) (ha : RepExt h acc av)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, natV i, iv, zv, lv, fv, av] h out t calls log)
    (hb : FieldArgsBounded calls callBound) (hsamp : SampleBoundG G fuel calls) :
    Heap.Extends h t ∧
      (verifyShardsWithFloorGF G fuel 1 S H Prf N i inp lch fch z0 acc).ok = 1 ∧
      RepExt t (verifyShardsWithFloorGF G fuel 1 S H Prf N i inp lch fch z0 acc).lastAcc out ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H Prf N i inp lch fch z0 acc).2, e ∈ log) := by
  simp only [FixedExecution.check, Bool.and_eq_true] at execOk
  obtain ⟨⟨⟨⟨⟨chOk, limbsOk⟩, _⟩, loopOk⟩, rowsOk⟩, shardLoopOk⟩ := execOk
  exact verify_shards_fixed_refinesGF shardLoopOk
    (fixedCalleesG chOk limbsOk loopOk rowsOk shardOk oodOk chFree shardFree hSok hOod hS2w)
    (sampleBoundG_tracePredMono G fuel) cap hh wh hp wp hn wn hPinsSmall hi hInpLen hz hl hf ha
    ob hb hsamp

/-- Callback-free oracle-parametric lenient refinement of `FixedIxvmKey::verify_batch_fixed`
against `Refine.LenientG.verifyBatchWithFloorGF G fuel 1 (sys kb) B`. -/
theorem verify_batch_fixed_closedGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {bv found : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (compat : fixedKeyMirrorCompat tbl (sys kb) = true)
    (rep : Refine.RepBatch h B bv) (ok : Refine.ProofDes.BatchProofOk 1 B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (sys kb) B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (sys kb) B).claims found ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (sys kb) B).2, e ∈ log) := by
  have callees := fixedCalleesG_of_programChecks (G := G) (fuel := fuel) checks chFree shardFree
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks, FixedExecution.check,
    FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨hk, budgetOk⟩, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, shared⟩, batchOk⟩, lengths⟩, _⟩, policy⟩⟩,
    ⟨_, shardLoopOk⟩⟩, _⟩, _⟩ := checks
  exact verify_batch_fixed_refinesGF batchOk shared lengths policy budgetOk shardLoopOk policyFree
    valid table hk compat callees (sampleBoundG_tracePredMono G fuel) rep ok hClTotal ob hb hsamp

/-- Callback-free oracle-parametric lenient observation of `Aggregation::aggr_verify_child_fixed`. -/
theorem verify_child_fixed_observedGF_closed {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables} {dv key r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (compat : fixedKeyMirrorCompat tbl (sys kb) = true)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  have callees := fixedCalleesG_of_programChecks (G := G) (fuel := fuel) checks chFree shardFree
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks, FixedExecution.check,
    FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨hk, budgetOk⟩, ⟨⟨⟨⟨⟨⟨⟨code, leafOk⟩, _⟩, shared⟩, batchOk⟩, lengths⟩, _⟩, policy⟩⟩,
    ⟨_, shardLoopOk⟩⟩, _⟩, _⟩ := checks
  exact verify_child_fixed_observedGF_of_callees (FixedDispatch.lookups code).2 leafOk batchOk
    shared lengths policy budgetOk shardLoopOk policyFree valid table hk compat callees
    (sampleBoundG_tracePredMono G fuel) ob hb hsamp

/-- Callback-free fixed-key leaf-slot dispatch returning `ChildG G kb ap ad false od log` directly
via `WireBridgeG.FixedChild.{RunG, acceptsG, verifyBatchBytesPinnedWeakOf}` and
`Oracle.CallsLog.runGTrace`. -/
theorem dispatch_leafG_closed {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : Refine.Aggr.B2M16.AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv) (vi : Canon ap.verifyIdx)
    (hfuel : fuel ≤ 64)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out h' cs log)
    (bound : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs) :
    ∃ od, out = wordsV od ∧ WordsCanon od ∧ ChildG G kb ap ad false od log := by
  have callees := fixedCalleesG_of_programChecks (G := G) (fuel := fuel) checks chFree shardFree
  simp only [FixedVerifier.programChecks, Bool.and_eq_true] at checks
  exact dispatch_leafG checks.1.1 policyFree valid table klen hdv vi callees
    (sampleBoundG_tracePredMono G fuel) hfuel ob bound hsamp

/-- Callback-free oracle-parametric observation of `Aggregation::aggr_child_check_env_digest`
covering both fixed-key IxVM leaf slots (`recursive = false`) and recursive aggregation slots
(`recursive = true`, using `RefineG.Combine.verifyBatchAtLeafG G fuel`). -/
theorem fixed_parent_observedGF_closed {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : Refine.Aggr.B2M16.AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h t : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (chFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv)
    (hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx) (auth : WordsCanon ad)
    (hfuel : fuel ≤ 64) (recursive : Bool)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [Refine.Aggr.FixedParent.tag recursive, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx,
        wordsV ad] h out t cs log)
    (bound : FieldArgsBounded cs callBound) (hsamp : SampleBoundG G fuel cs) :
    ∃ od, out = wordsV od ∧ WordsCanon od ∧ ChildG G kb ap ad recursive od log := by
  have callees := fixedCalleesG_of_programChecks (G := G) (fuel := fuel) checks chFree shardFree
  simp only [FixedVerifier.programChecks, Bool.and_eq_true] at checks
  exact fixed_parent_observedGF checks.1.1 policyFree valid table klen hdv hda vi ai auth callees
    (sampleBoundG_tracePredMono G fuel) hfuel recursive ob bound hsamp

/-! ## Section 5: Fixed-Key Shard Interval (`FixedInterval` Lift) -/

/-- Lenient oracle-parametric lift of `AggregatePure.aggrVerifyRangeWithFloor`. -/
def aggrVerifyRangeWithFloorGF (G : ByteOracleFn) (fuel enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) :
    Nat → ByteList → ExtGl → ExtGl → ExtGl → ExtGl → VerifyRangeOut
  | 0, _, _, _, _, acc =>
    match proofs with
    | .nil => { ok := 1, residual := acc }
    | .cons _ _ => { ok := 0, residual := extZero }
  | n + 1, input, lch, fch, z0, acc =>
    match headers, proofs with
    | .cons h hrest, .cons p prest =>
      let r := verifyShardWithFloorGF G fuel enforceFloor S h shard p input lch fch z0
        (nextPins pinned)
      if r.ok == 0 then { ok := 0, residual := extZero }
      else aggrVerifyRangeWithFloorGF G fuel enforceFloor S hrest prest (restPins pinned)
        (shard + 1) n input lch fch z0 (extAdd acc r.lastAcc)
    | _, _ => { ok := 0, residual := extZero }

/-- Strict (`fuel = 64`) oracle-parametric lift of `AggregatePure.aggrVerifyRangeWithFloor`. -/
def aggrVerifyRangeWithFloorG (G : ByteOracleFn) (enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) :
    Nat → ByteList → ExtGl → ExtGl → ExtGl → ExtGl → VerifyRangeOut
  | 0, _, _, _, _, acc =>
    match proofs with
    | .nil => { ok := 1, residual := acc }
    | .cons _ _ => { ok := 0, residual := extZero }
  | n + 1, input, lch, fch, z0, acc =>
    match headers, proofs with
    | .cons h hrest, .cons p prest =>
      let r := verifyShardWithFloorG G enforceFloor S h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, residual := extZero }
      else aggrVerifyRangeWithFloorG G enforceFloor S hrest prest (restPins pinned)
        (shard + 1) n input lch fch z0 (extAdd acc r.lastAcc)
    | _, _ => { ok := 0, residual := extZero }

/-- Query-logging counterpart of `aggrVerifyRangeWithFloorG`. -/
def aggrVerifyRangeWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) :
    Nat → ByteList → ExtGl → ExtGl → ExtGl → ExtGl → VerifyRangeOut × OracleTrace
  | 0, _, _, _, _, acc =>
    match proofs with
    | .nil => logPure { ok := 1, residual := acc }
    | .cons _ _ => logPure { ok := 0, residual := extZero }
  | n + 1, input, lch, fch, z0, acc =>
    match headers, proofs with
    | .cons h hrest, .cons p prest =>
      logBind (verifyShardWithFloorGWithLog G enforceFloor S h shard p input lch fch z0
          (nextPins pinned)) fun r =>
        if r.ok == 0 then logPure { ok := 0, residual := extZero }
        else aggrVerifyRangeWithFloorGWithLog G enforceFloor S hrest prest (restPins pinned)
          (shard + 1) n input lch fch z0 (extAdd acc r.lastAcc)
    | _, _ => logPure { ok := 0, residual := extZero }

theorem aggrVerifyRangeWithFloorGF_64 (G : ByteOracleFn) (enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard n : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) :
    aggrVerifyRangeWithFloorGF G 64 enforceFloor S headers proofs pinned shard n input lch fch z0 acc =
      aggrVerifyRangeWithFloorG G enforceFloor S headers proofs pinned shard n input lch fch z0 acc := by
  induction n generalizing headers proofs pinned shard acc with
  | zero => cases proofs <;> simp [aggrVerifyRangeWithFloorGF, aggrVerifyRangeWithFloorG]
  | succ n ih =>
    cases headers with
    | nil => simp [aggrVerifyRangeWithFloorGF, aggrVerifyRangeWithFloorG]
    | cons h hrest =>
      cases proofs with
      | nil => simp [aggrVerifyRangeWithFloorGF, aggrVerifyRangeWithFloorG]
      | cons p prest =>
        simp only [aggrVerifyRangeWithFloorGF, aggrVerifyRangeWithFloorG,
          verifyShardWithFloorGF_64 G]
        split <;> [rfl; exact ih _ _ _ _ _]

theorem aggrVerifyRangeWithFloorG_keyedDigest (enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard n : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) :
    aggrVerifyRangeWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor S headers proofs pinned
        shard n input lch fch z0 acc =
      aggrVerifyRangeWithFloor enforceFloor S headers proofs pinned shard n input lch fch z0 acc := by
  induction n generalizing headers proofs pinned shard acc with
  | zero => cases proofs <;> simp [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloor]
  | succ n ih =>
    cases headers with
    | nil => simp [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloor]
    | cons h hrest =>
      cases proofs with
      | nil => simp [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloor]
      | cons p prest =>
        simp only [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloor,
          verifyShardWithFloorG_keyedDigest]
        split <;> [rfl; exact ih _ _ _ _ _]

theorem aggrVerifyRangeWithFloorGWithLog_tracksV6 (enforceFloor : Nat) (S : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard n : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) :
    TracksV6Queries
      (fun G => aggrVerifyRangeWithFloorG G enforceFloor S headers proofs pinned shard n input lch
        fch z0 acc)
      (fun G => aggrVerifyRangeWithFloorGWithLog G enforceFloor S headers proofs pinned shard n input
        lch fch z0 acc) := by
  induction n generalizing headers proofs pinned shard acc with
  | zero => cases proofs <;> (simp only [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloorGWithLog]; exact TracksV6Queries.pure _)
  | succ n ih =>
    cases headers with
    | nil => simp only [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloorGWithLog]; exact TracksV6Queries.pure _
    | cons h hrest =>
      cases proofs with
      | nil => simp only [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloorGWithLog]; exact TracksV6Queries.pure _
      | cons p prest =>
        simp only [aggrVerifyRangeWithFloorG, aggrVerifyRangeWithFloorGWithLog]
        refine TracksV6Queries.bind
          (verifyShardWithFloorGWithLog_tracksV6 enforceFloor S h shard p input lch fch z0
            (nextPins pinned))
          fun r => TracksV6Queries.ite ((r.ok == 0) = true)
            (fun _ => TracksV6Queries.pure ({ ok := 0, residual := extZero } : VerifyRangeOut))
            (fun _ => ih hrest prest (restPins pinned) (shard + 1) (extAdd acc r.lastAcc))

/-- Callback-free oracle-parametric lenient refinement of `Aggregation::aggr_verify_range_fixed`,
mirroring `Refine.Aggr.FixedInterval.result` against `aggrVerifyRangeWithFloorGF G fuel 1`, with
`aggrVerifyRangeWithFloorGWithLog` query-log inclusion when `fuel ≤ 64`. -/
theorem aggr_verify_range_fixed_refinesGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {tbl : FlatIxvmTables} {S : SysKey}
    {H : ShardHeaderList} {N : OpenedRound} {i n : Nat} {cursor : F}
    {input : ByteList} {z0 lch fch acc : ExtGl} {h t : Heap F}
    {hv nv iv zv lv fv av r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (code : FixedInterval.check s = true)
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (cap : i + n ≤ 2 ^ 32)
    (hh : Refine.RepShardHeaderList h H hv)
    (hn : Refine.RepOpenedRound h N nv)
    (wn : ∀ pins ∈ roundL N, Refine.ProofDes.ExtListListWf countBound pins)
    (small : ∀ pins ∈ roundL N, pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h input iv) (len : byteListLen input < 2 ^ 58)
    (hz : Refine.RepExt h z0 zv) (hl : Refine.RepExt h lch lv)
    (hf : Refine.RepExt h fch fv) (ha : Refine.RepExt h acc av)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_range_fixed"
      [hv, nv, .field cursor, natV i, natV n, iv, zv, lv, fv, av] h r t cs log)
    (bound : Bounded cs) (sample : SampleBoundG G fuel cs) :
    Heap.Extends h t ∧
      ∃ (P : ShardProofList) (total : SourceValue F),
        (proofsL P).length = n ∧ (∀ q ∈ proofsL P, Refine.ProofDes.ShardProofWf countBound q) ∧
        n ≤ (headersL H).length ∧ n ≤ (roundL N).length ∧
        r = .tuple [total, .field (cursor + (sumSz szProof (proofsL P) : F))] ∧
        let out := aggrVerifyRangeWithFloorGF G fuel 1 S H P N i n input lch fch z0 acc
        out.ok = 1 ∧ Refine.RepExt t out.residual total ∧
        (fuel ≤ 64 →
          ∀ e ∈ (aggrVerifyRangeWithFloorGWithLog G 1 S H P N i n input lch fch z0 acc).2,
            e ∈ log) := by
  obtain ⟨lookup, shared⟩ := Bool.and_eq_true_iff.mp code
  induction n generalizing H N i cursor acc h hv nv av cs log with
  | zero =>
    cases Refine.Aggr.FixedExtG.Paths.«Aggregation::aggr_verify_range_fixed».obsG
        (FixedDispatch.lookup_of_match lookup) rfl ob with
    | n0 _ hr ht _ _ =>
      subst hr ht
      refine ⟨Heap.Extends.refl _, .nil, av, rfl, by simp [proofsL], Nat.zero_le _, Nat.zero_le _,
        by simp [proofsL, Refine.Range.sumSz_nil], by simp [aggrVerifyRangeWithFloorGF],
        by simpa [aggrVerifyRangeWithFloorGF] using ha, fun _ e he => ?_⟩
      simp [aggrVerifyRangeWithFloorGWithLog] at he
    | other => contradiction
  | succ n ih =>
    cases Refine.Aggr.FixedExtG.Paths.«Aggregation::aggr_verify_range_fixed».obsG
        (FixedDispatch.lookup_of_match lookup) rfl ob with
    | n0 he =>
      have cn : Canon (n + 1) := by show n + 1 < 18446744069414584321; omega
      exact (Refine.Range.natV_succ_ne_zero cn he).elim
    | other =>
      rename_i xh xhr xpin xnr m1 reads lReads xp j val m2 calls lCalls recs lRecs next remain
        sum m3 adds lAdds _ ldH ldN read verify inc dec add recur trace hlog
      rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.roundNodeEnum_eq] at ldN
      obtain ⟨hd, hs, eqH, header, tailH⟩ := repList_cons hh ldH
      obtain ⟨pins, ns, eqN, pinned, tailN⟩ := repList_cons hn ldN
      cases H with
      | nil => cases eqH
      | cons _ H =>
      cases N with
      | nil => cases eqN
      | cons _ N =>
      cases eqH
      cases eqN
      have read' := drop_sharedG shared (by solve_mem) (by solve_mem) read
      obtain ⟨e1, q, qv, wf, proof, pair⟩ := Refine.ProofDes.read_proof_shape read'.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      have part : calls ⊆ cs := by rw [trace]; solve_call_sub
      have infV : lCalls <:+: log := by rw [hlog]; solve_log_infix
      obtain ⟨e2, good, last, hLogV⟩ := verify_shard_fixed_refinesGF shardOk oodOk shardFree
        hSok hOod hS2w (Refine.repShardHeader_mono e1 header) (by omega : i < 2 ^ 32)
        (Refine.ProofDes.repProof_toRep proof) wf (RepBytes.mono e1 hi) len
        (Refine.repExt_mono e1 hl) (Refine.repExt_mono e1 hf) (Refine.repExt_mono e1 hz)
        (Refine.repExtListList_mono e1 pinned) (wn _ (by simp [roundL]))
        (small _ (by simp [roundL])) verify (bound.mono part) (sample.mono part)
      obtain ⟨e3, plus⟩ := eg3Add_leaf
        (repExt_iff_rep.2 (Refine.repExt_mono (e1.trans e2) ha)) (repExt_iff_rep.2 last)
        (drop_sharedG shared (by solve_mem) (by solve_mem) add)
      have ext := e1.trans (e2.trans e3)
      obtain rfl := natV_add_one inc
      obtain rfl := Refine.Range.sub_one_natV dec
      have tail : recs ⊆ cs := by rw [trace]; solve_call_sub
      have infR : lRecs <:+: log := by rw [hlog]; solve_log_infix
      obtain ⟨e4, P, total, size, well, hlen, nlen, ret, ok, residual, hLogR⟩ :=
        ih (H := H) (N := N) (i := i + 1) (by omega)
          (Refine.repShardHeaderList_mono ext tailH)
          (Refine.repOpenedRound_mono ext tailN)
          (fun ps mem => wn ps (by simp [roundL, mem]))
          (fun ps mem => small ps (by simp [roundL, mem]))
          (RepBytes.mono ext hi) (Refine.repExt_mono ext hz) (Refine.repExt_mono ext hl)
          (Refine.repExt_mono ext hf) (repExt_iff_rep.1 plus) recur
          (bound.mono tail) (sample.mono tail)
      refine ⟨ext.trans e4, .cons q P, total, by simp [proofsL, size], ?_,
        by simpa [headersL] using hlen, by simpa [roundL] using nlen, ?_,
        by simpa [aggrVerifyRangeWithFloorGF, nextPins, restPins, good] using ok,
        by simpa [aggrVerifyRangeWithFloorGF, nextPins, restPins, good] using residual, ?_⟩
      · intro q' mem
        simp only [proofsL, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact wf
        · exact well q' mem
      · rw [ret]
        simp only [proofsL, Refine.Range.sumSz_cons]
        push_cast
        ring_nf
      · intro hle e he
        have hShFst : (verifyShardWithFloorGWithLog G 1 S hd i q input lch fch z0 pins).1 =
            verifyShardWithFloorGF G fuel 1 S hd i q input lch fch z0 pins :=
          ((verifyShardWithFloorGWithLog_tracks 1 S hd i q input lch fch z0 pins).val_eq G).trans
            (verifyShardWithFloorGF_eq_pureG_of_le hle (by omega))
        unfold aggrVerifyRangeWithFloorGWithLog at he
        simp only [nextPins, restPins, mem_logBind_snd, hShFst, good, beq_iff_eq,
          Nat.one_ne_zero, ↓reduceIte] at he
        rcases he with he | he
        · exact infV.subset (hLogV hle e he)
        · exact infR.subset (hLogR hle e he)

/-- Strict `fuel = 64` specialization of `aggr_verify_range_fixed_refinesGF` targeting
`aggrVerifyRangeWithFloorG G 1`. -/
theorem aggr_verify_range_fixed_refinesG {s : Source F} {G : ByteOracleFn}
    {tbl : FlatIxvmTables} {S : SysKey}
    {H : ShardHeaderList} {N : OpenedRound} {i n : Nat} {cursor : F}
    {input : ByteList} {z0 lch fch acc : ExtGl} {h t : Heap F}
    {hv nv iv zv lv fv av r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (code : FixedInterval.check s = true)
    (shardOk : FixedShard.check s tbl S = true)
    (oodOk : FixedVerifier.oodChecks s tbl S.circuits = true)
    (shardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hSok : SysOk S) (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (cap : i + n ≤ 2 ^ 32)
    (hh : Refine.RepShardHeaderList h H hv)
    (hn : Refine.RepOpenedRound h N nv)
    (wn : ∀ pins ∈ roundL N, Refine.ProofDes.ExtListListWf countBound pins)
    (small : ∀ pins ∈ roundL N, pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h input iv) (len : byteListLen input < 2 ^ 58)
    (hz : Refine.RepExt h z0 zv) (hl : Refine.RepExt h lch lv)
    (hf : Refine.RepExt h fch fv) (ha : Refine.RepExt h acc av)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_range_fixed"
      [hv, nv, .field cursor, natV i, natV n, iv, zv, lv, fv, av] h r t cs log)
    (bound : Bounded cs) (sample : SampleBoundG G 64 cs) :
    Heap.Extends h t ∧
      ∃ (P : ShardProofList) (total : SourceValue F),
        (proofsL P).length = n ∧ (∀ q ∈ proofsL P, Refine.ProofDes.ShardProofWf countBound q) ∧
        n ≤ (headersL H).length ∧ n ≤ (roundL N).length ∧
        r = .tuple [total, .field (cursor + (sumSz szProof (proofsL P) : F))] ∧
        let out := aggrVerifyRangeWithFloorG G 1 S H P N i n input lch fch z0 acc
        out.ok = 1 ∧ Refine.RepExt t out.residual total ∧
        ∀ e ∈ (aggrVerifyRangeWithFloorGWithLog G 1 S H P N i n input lch fch z0 acc).2,
          e ∈ log := by
  obtain ⟨ext, P, total, sz, wf, hlen, nlen, ret, hok, hres, hlg⟩ :=
    aggr_verify_range_fixed_refinesGF code shardOk oodOk shardFree hSok hOod hS2w cap hh hn wn
      small hi len hz hl hf ha ob bound sample
  rw [aggrVerifyRangeWithFloorGF_64 G] at hok hres
  exact ⟨ext, P, total, sz, wf, hlen, nlen, ret, hok, hres, hlg (Nat.le_refl 64)⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'RefineG.FixedShard.batch_challenges_fixed_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batch_challenges_fixed_refinesGF

/-- info: 'RefineG.FixedShard.verify_shard_fixed_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shard_fixed_refinesGF

/-- info: 'RefineG.FixedShard.fixedCalleesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedCalleesG

/-- info: 'RefineG.FixedShard.verify_shards_fixed_closedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shards_fixed_closedGF

/-- info: 'RefineG.FixedShard.verify_batch_fixed_closedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_fixed_closedGF

/-- info: 'RefineG.FixedShard.verify_child_fixed_observedGF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_fixed_observedGF_closed

/-- info: 'RefineG.FixedShard.dispatch_leafG_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch_leafG_closed

/-- info: 'RefineG.FixedShard.fixed_parent_observedGF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_parent_observedGF_closed

/-- info: 'RefineG.FixedShard.aggr_verify_range_fixed_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_verify_range_fixed_refinesGF

end RefineG.FixedShard

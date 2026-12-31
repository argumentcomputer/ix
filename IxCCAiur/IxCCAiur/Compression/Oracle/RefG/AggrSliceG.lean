import IxCCAiur.Compression.Oracle.RefG.KeyHeapsG
import IxCCAiur.Compression.Oracle.RefG.AggrBatchG
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.DerivedObsGAggr
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import IxCCAiur.Compression.Refine.Aggr.Final
import IxCCAiur.Compression.Refine.Aggr.EntryLeavesClosed
import IxCCAiur.Compression.Refine.Aggr.FixedVerifier
import IxCCAiur.Compression.Refine.Aggr.FixedBatch

/-! # Oracle-Parametric Aggregation Child-Check and Entry Refinement (`RefineG.AggrSlice`)

Lifts the aggregation child-check and `MultiStark::ix_aggr` refinement slice
(`Refine.Aggr.{Core, Dec, Seg, ChildCheck, Cced, Shapes, Dyn, Slice, Headline, Weak,
Entry, Final, FixedVerifier, FixedDispatch}`) from `ObsFn` against concrete `keyedDigest`
to `Oracle.ObsFnGBridge.ObsFnV6 W G` against an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs explicitly throughout.

## Structure

1. **Pure mirror core, canonical proof encoding, and log/infix helpers:**
   - `verifyBatchBytesCoreG_of_steps`, `verifyBatchBytesCoreGF_of_steps`,
     `verifyBatchBytesCoreGWithLog_snd_of_steps`, `aggrVerifyChildBytesGWithLog_snd_subset`.
   - `verifyBatchWithFloorGF_claims_eq`, `batchProofWf_of_acceptGF`,
     `verifyBatchBytesCoreGF_of_accept` (arbitrary oracle `G` and sampler fuel `fuel`).
2. **Static closure, drop-down to `ObsFn`, and `ObsFnG` world transfer:**
   - `obsG_calls_mem_of_body` and `obsG_calls_mem_of_closed` reusing `Refine.Aggr.Closed`.
   - `obsFnV6_toObsFn_of_leaf` and `obsFnV6_toObsFn_of_leafBody` dropping oracle-free
     sub-derivations back to `ObsFn W` with `log = []`.
   - `obsFnG_transfer` and `obsFnG_of_sharedCalls` moving `ObsFnG` across `Transfer.Agree`.
3. **Callback interfaces:**
   - `SliceLeavesGOn`, `SliceLeavesG`, `VerifyBatchAtLeafG`, `WeakLeafG`, `ChildWeakBridgeG`.
4. **Child-check observation predicates and `ix_aggr` slice:**
   - `ChildFactsG`, `CheckOkG`, `GoodG`, `IxAggrGoodGOn`, `IxAggrGoodG` exposing, for every
     child check, its `StarkVerifier::verify_batch` sub-derivation with sub-log `log' <:+: log`.
   - `ix_aggr_goodG_on` and `ix_aggr_goodG` (discharging `EntryLeaves` via `entryLeaves_closed`).
   - `ix_aggr_children_acceptedG`, `ix_aggr_children_weakAcceptedG`, `children_acceptedG`,
     and `children_weakAcceptedG` (with `_on` variants), exposing per-child sub-log inclusion
     and `CallsLogged` against the parent `ix_aggr` log.
5. **Direct child-verifier refinement (`FixedVerifier` lift):**
   - `ChildBatchGF`, `ChildObservedGF`, `ChildObservedGF.single`, `verify_child_observedGF`.
6. **Fixed-key dispatch lift (`FixedDispatchG`):**
   - `BatchObsG`, `verify_child_fixedG`, `fixed_batch_entryG`, `VerifyBatchFixedLeafG`,
     `verify_child_fixed_observedGF`.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace RefineG.AggrSlice

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open StarkWire CompressWrapPure CompressWrapPureG RecursionEntryPure
open Oracle.ObsFnGBridge
open CallsLogBase
open Refine.LenientG
open Refine.Aggr (KeysAt)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr allowedV64 allowedA64 b2m16KeyDigest)
open Refine (Canon natV RepBytes RepU64ListList repU64ListList_mono
  FieldArgsBounded callBound)
open Refine.Aggr (RepIface avcName readSystemName readClaimsName verifyBatchName
  loadSysName dynLinkName nextCall lastCall streamArg batchArg pinOf childAt checkIdx
  childDec idxOf_spec wordsV keyDigest Proj8 nextCall_append_left nextCall_append_right
  lastCall_append_left lastCall_append_right lastCall_split nextCall_split
  find?_append_some find?_append_of_none find?_reverse_none repBytes_nil repLinked_load
  ne_of_leaf ne_avc_of_beq_false u64ListList_eq_single streamBytes_of_stream
  leafNames leafNames_closed innerNames innerNames_closed InnerSeg avcName_not_inner
  readClaims_body readSystem_body envelope_body AllIn Closed sourceCalls_toExpr
  obs_calls_mem_of_body obs_calls_mem_of_closed body_of_check
  allowedV allowedA addrWords ExternalCheck ofUInt8List_eq_ofBytes
  digestWordsEqNat_self proj8_wordsV keyDigest_canon addrWords_canon EntryLeaves)
open Refine.StarkVerifier (SysOk OodKeyOk ClaimsTotalOk ClaimsShort readSystem_extra_ok
  read_claims_refines_lax claimsTotalOk_of_readClaimsLax closurePairsBoundsLeaf_closed
  pinsInputOk_of_pinsOk validBytes_encodeBatchProof
  shardHeaderListLen_eq shardProofListLen_eq batchClaims_toL
  circuitsL_toL extssL_toL oodLoop_round_bounds selectActiveCircuits_mem countOnes_le)
open Refine.ProofDes (headersL proofsL messagesL roundL openingsL stepsL extsL digestsL
  u64sssL countBound)
open Refine.SysDes (readClaimsLax)

open private Refine.StarkVerifier.frontierSortFuel_len
  Refine.StarkVerifier.dropIndexBits_len
  Refine.StarkVerifier.queryLoop_u64_and_sibs
  Refine.StarkVerifier.roundWf_of_bounded
  Refine.StarkVerifier.assertSameNatList_len
  Refine.StarkVerifier.heightsMax_heightsPrep_le
  Refine.StarkVerifier.extractStepSibs_mem
  Refine.StarkVerifier.mem_extractStepSibs
  Refine.StarkVerifier.oodLoop_ok01
  Refine.StarkVerifier.ne_zero_of_ite_zero
  Refine.StarkVerifier.pinnedOpenings_bounds
  Refine.StarkVerifier.ite_batch_ok_bb
  Refine.StarkVerifier.ofBytes_byteListToUInt8List
  Refine.StarkVerifier.assertSameClaims_lengths
  from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

open Refine.StarkVerifier (frontierSortFuel_len dropIndexBits_len queryLoop_u64_and_sibs
  roundWf_of_bounded assertSameNatList_len heightsMax_heightsPrep_le extractStepSibs_mem
  mem_extractStepSibs oodLoop_ok01 ne_zero_of_ite_zero pinnedOpenings_bounds ite_batch_ok_bb
  ofBytes_byteListToUInt8List assertSameClaims_lengths)

open private Refine.Aggr.nil_of_load
  from IxCCAiur.Compression.Refine.Aggr.FixedVerifier

open private Refine.Aggr.FixedDispatch.leafHelpers
  from IxCCAiur.Compression.Refine.Aggr.FixedDispatch

open private Refine.Aggr.bytesToAddrClosedNames
  Refine.Aggr.bytesToAddrClosedNames_closed
  Refine.Aggr.not_mem_bytesToAddrClosedNames
  from IxCCAiur.Compression.Refine.Aggr.Dyn

open Refine.Aggr (nil_of_load bytesToAddrClosedNames bytesToAddrClosedNames_closed
  not_mem_bytesToAddrClosedNames)

/-! ## Section 1: Pure Mirror Core, Canonical Encoding, and Log/Infix Helpers -/

/-! ### Infix helpers -/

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

/-! ## Section 2: Static Closure, Drop-to-`ObsFn`, and `ObsFnG` World Transfer -/

private theorem leafNames_v6Free : leafNames.all (fun n => !v6IsOracle n) = true := by
  decide +kernel

private theorem v6IsOracle_false_of_leaf {n : String} (hn : n ∈ leafNames) :
    v6IsOracle n = false := by
  have h := List.all_eq_true.mp leafNames_v6Free n hn
  simpa using h

private theorem obsFnV6_toObsFn_of_leaf {G : ByteOracleFn} {name : String}
    (hn : name ∈ leafNames) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_no_oracle ob (v6IsOracle_false_of_leaf hn) fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_closed leafNames_closed ob hn c hc)

private theorem obsFnV6_toObsFn_of_leafBody {G : ByteOracleFn} {name : String}
    (hroot : v6IsOracle name = false) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hbody : ∀ types locals expr, W.prepare name args = .ok (types, locals, expr) →
      AllIn (· ∈ leafNames) (sourceCalls types expr)) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_no_oracle ob hroot fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_body leafNames_closed ob hbody c hc)

private theorem innerSeg_of_obsG {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List α}
    (ob : ObsFnG W isOracle O name args h r h' cs log) (hn : name ∈ innerNames) :
    InnerSeg cs :=
  obsG_calls_mem_of_closed innerNames_closed ob hn

/-! ## Section 3: Callback Structures -/

/-- A predicate on an observed execution's recorded call list and oracle log (for example,
an oracle-parametric rejection-sampling bound `SampleBoundG G fuel`). -/
abbrev TracePred : Type := List (Call F) → List V6Entry → Prop

/-- Downward closure of a `TracePred` under call-list subsets and log infixes. -/
def TracePredMono (P : TracePred) : Prop :=
  ∀ {cs₁ cs₂ : List (Call F)} {l₁ l₂ : List V6Entry},
    cs₁ ⊆ cs₂ → l₁ <:+: l₂ → P cs₂ l₂ → P cs₁ l₁

/-- Oracle-parametric callee assumptions of the child check, parameterized by a trace predicate
`P` (such as a per-execution sampler bound). All eleven hash-free fields match
`Refine.Aggr.SliceLeaves R` verbatim; `verify_batchG` uses `ObsFnV6 W G`,
`verifyBatchWithFloorGF G fuel 1`, and exposes log inclusion when `fuel ≤ 64`. -/
structure SliceLeavesGOn (R : RepIface) (G : ByteOracleFn) (fuel : Nat) (P : TracePred) : Prop where
  repSys_mono : HeapMono₂ R.RepSys
  repBatch_mono : HeapMono₂ R.RepBatch
  absBatch_of_rep : ∀ {h : Heap F} {B : BatchProof} {v : SourceValue F},
    R.RepBatch h B v → R.absBatch h v = some B
  roundtrip : ∀ {pin : Nat} {B : BatchProof}, R.BatchOk pin B →
    readBatchProof pin (WireBridge.ofBytes (R.encodeProof pin B)) = ⟨1, B, .nil⟩
  read_byte_stream : ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r
  pack_hash : ∀ {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F},
    Stream h l s → l.length < 2 ^ 64 →
    EvalFn W "Blake3::hash" [s] h d h1 → EvalFn W "Blake3::pack_digest" [d] h1 r h2 →
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l)
  read_system : ∀ {s r : SourceValue F} {h h' : Heap F} {kb : ByteList},
    EvalFn W "SystemDeserialize::read_system" [s] h r h' → RepBytes h kb s →
    Heap.Extends h h' ∧ ∃ (sysV restV : SourceValue F) (rb : ByteList),
      r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ R.RepSys h' (readSystem kb).val sysV)
  read_claims : ∀ {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {cb : ByteList},
    ObsFn W "StarkVerifier::read_claims" [s] h r h' cs → FieldArgsBounded cs callBound →
    RepBytes h cb s →
    Heap.Extends h h' ∧ ∃ (cv restV : SourceValue F) (rb : ByteList),
      r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv)
  sys_pinning : ∀ {sysV r : SourceValue F} {h h' : Heap F} {S : SysKey},
    EvalFn W "StarkVerifier::sys_pinning" [sysV] h r h' → R.RepSys h S sysV →
    h' = h ∧ r = natV S.params.pinning
  read_batch : ∀ {idx r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList},
    ObsFn W "ProofDeserialize::read_batch" [idx, natV (readSystem kb).val.params.pinning] h r h'
      cs → FieldArgsBounded cs callBound → (readSystem kb).ok = 1 →
    Heap.Extends h h' ∧ ∃ (bv stop : SourceValue F) (B : BatchProof),
      r = .tuple [bv, stop] ∧ R.BatchOk (readSystem kb).val.params.pinning B ∧ R.RepBatch h' B bv
  verify_batchG : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {log : List V6Entry} {kb : ByteList} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound → P cs log →
    (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
    R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)
  assert_same_claims : ∀ {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList},
    EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h' →
    RepU64ListList h x a → RepU64ListList h y b →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1

/-- Unconditional oracle-parametric callee assumptions of the child check (exact twin of
`Refine.Aggr.SliceLeaves R` with `ObsFnV6 W G`, `verifyBatchWithFloorGF G fuel 1`, and log
inclusion when `fuel ≤ 64`). -/
structure SliceLeavesG (R : RepIface) (G : ByteOracleFn) (fuel : Nat) : Prop where
  repSys_mono : HeapMono₂ R.RepSys
  repBatch_mono : HeapMono₂ R.RepBatch
  absBatch_of_rep : ∀ {h : Heap F} {B : BatchProof} {v : SourceValue F},
    R.RepBatch h B v → R.absBatch h v = some B
  roundtrip : ∀ {pin : Nat} {B : BatchProof}, R.BatchOk pin B →
    readBatchProof pin (WireBridge.ofBytes (R.encodeProof pin B)) = ⟨1, B, .nil⟩
  read_byte_stream : ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r
  pack_hash : ∀ {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F},
    Stream h l s → l.length < 2 ^ 64 →
    EvalFn W "Blake3::hash" [s] h d h1 → EvalFn W "Blake3::pack_digest" [d] h1 r h2 →
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l)
  read_system : ∀ {s r : SourceValue F} {h h' : Heap F} {kb : ByteList},
    EvalFn W "SystemDeserialize::read_system" [s] h r h' → RepBytes h kb s →
    Heap.Extends h h' ∧ ∃ (sysV restV : SourceValue F) (rb : ByteList),
      r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ R.RepSys h' (readSystem kb).val sysV)
  read_claims : ∀ {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {cb : ByteList},
    ObsFn W "StarkVerifier::read_claims" [s] h r h' cs → FieldArgsBounded cs callBound →
    RepBytes h cb s →
    Heap.Extends h h' ∧ ∃ (cv restV : SourceValue F) (rb : ByteList),
      r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv)
  sys_pinning : ∀ {sysV r : SourceValue F} {h h' : Heap F} {S : SysKey},
    EvalFn W "StarkVerifier::sys_pinning" [sysV] h r h' → R.RepSys h S sysV →
    h' = h ∧ r = natV S.params.pinning
  read_batch : ∀ {idx r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList},
    ObsFn W "ProofDeserialize::read_batch" [idx, natV (readSystem kb).val.params.pinning] h r h'
      cs → FieldArgsBounded cs callBound → (readSystem kb).ok = 1 →
    Heap.Extends h h' ∧ ∃ (bv stop : SourceValue F) (B : BatchProof),
      r = .tuple [bv, stop] ∧ R.BatchOk (readSystem kb).val.params.pinning B ∧ R.RepBatch h' B bv
  verify_batchG : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {log : List V6Entry} {kb : ByteList} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound →
    (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
    R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)
  assert_same_claims : ∀ {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList},
    EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h' →
    RepU64ListList h x a → RepU64ListList h y b →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1

/-- Lift `SliceLeavesG R G fuel` to `SliceLeavesGOn R G fuel P` for any trace predicate `P`. -/
theorem SliceLeavesG.toOn {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (P : TracePred := fun _ _ => True) :
    SliceLeavesGOn R G fuel P where
  repSys_mono := L.repSys_mono
  repBatch_mono := L.repBatch_mono
  absBatch_of_rep := L.absBatch_of_rep
  roundtrip := L.roundtrip
  read_byte_stream := L.read_byte_stream
  pack_hash := L.pack_hash
  read_system := L.read_system
  read_claims := L.read_claims
  sys_pinning := L.sys_pinning
  read_batch := L.read_batch
  verify_batchG ob hb _ := L.verify_batchG ob hb
  assert_same_claims := L.assert_same_claims

/-- Reuse all eleven hash-free fields of an existing `Refine.Aggr.SliceLeaves R`, supplying only
the oracle-parametric `verify_batchG` obligation. -/
theorem SliceLeavesGOn.ofSliceLeaves {R : RepIface} (L : Refine.Aggr.SliceLeaves R)
    (G : ByteOracleFn) (fuel : Nat) (P : TracePred)
    (hvb : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
        {log : List V6Entry} {kb : ByteList} {B : BatchProof},
      ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
      FieldArgsBounded cs callBound → P cs log →
      (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
      R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
      Heap.Extends h h' ∧
        (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
        RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)) :
    SliceLeavesGOn R G fuel P where
  repSys_mono := L.repSys_mono
  repBatch_mono := L.repBatch_mono
  absBatch_of_rep := L.absBatch_of_rep
  roundtrip := L.roundtrip
  read_byte_stream := L.read_byte_stream
  pack_hash := L.pack_hash
  read_system := L.read_system
  read_claims := L.read_claims
  sys_pinning := L.sys_pinning
  read_batch := L.read_batch
  verify_batchG := hvb
  assert_same_claims := L.assert_same_claims

/-- Callback interface for `StarkVerifier::verify_batch_at` under `ObsFnV6 W G` (exact twin of
`Refine.StarkVerifier.verify_batch_at_refinesF` with log inclusion when `fuel ≤ 64`). -/
structure VerifyBatchAtLeafG (G : ByteOracleFn) (fuel : Nat) (P : TracePred) : Prop where
  verify_batch_atG : ∀ {S : SysKey} {C : U64ListList} {i : F}
      {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
    Refine.RepSys h S sv → SysOk S →
    OodKeyOk S.circuits S.prepIndices →
    (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) →
    S.transcriptLimbs.toL.length < 2 ^ 20 →
    (digestsL (optCommitCap S.prepCommit)).length ≤ 1 →
    RepU64ListList h C cv → ClaimsTotalOk C (2 ^ 32) →
    ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log →
    FieldArgsBounded cs callBound → P cs log →
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorGF G fuel 1 S B).claims C = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log)

/-- Oracle-parametric twin of `Refine.Aggr.WeakLeaf R`, replacing `ObsFn W` with `ObsFnV6 W G`
and `WireBridge.restDerivedBQ (fun _ => 0)` with
`WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G`. -/
structure WeakLeafG (R : RepIface) (G : ByteOracleFn) : Prop where
  verify_batch_rest : ∀ {sysV bv r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry} {l : List UInt8} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound →
    (readSystem (WireBridge.ofBytes l)).ok = 1 →
    R.RepSys h (readSystem (WireBridge.ofBytes l)).val sysV →
    R.BatchOk (pinOf l) B → R.RepBatch h B bv →
    ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey ⟨l.toArray⟩ = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
      WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G ⟨l.toArray⟩
        ⟨(R.encodeProof (pinOf l) B).toArray⟩ k = true

/-- Exact oracle-parametric type of `WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted` for an
arbitrary oracle `G`. Note that `aggrVerifyChildBytesG G kind` takes the child `kind : Nat`
(0 for `dV`, nonzero for `dA`) and hardcodes security floor `1`, while
`restDerivedBQG (fun _ => 0) G` takes `qlog` before `G`. -/
def ChildWeakBridgeG (G : ByteOracleFn) : Prop :=
  ∀ {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat},
    (∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA
      (CompressWrapSpec.ofUInt8List kb.data.toList)
      (CompressWrapSpec.ofUInt8List cb.data.toList)
      (CompressWrapSpec.ofUInt8List pb.data.toList) = 1) →
    (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1 →
    u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).claim =
      len →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
    Ix.Cert.MultiStark.Pinned.keyOk k = true →
    Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
    WireBridge.keyRowWeightsMirrorOk k = true →
    Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true →
    Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
    WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true →
    WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true

/-! ## Section 4: `ChildFactsG`, `CheckOkG`, `GoodG`, and `IxAggrGoodG` -/

/-- Oracle-parametric twin of `Refine.Aggr.ChildFacts`: in addition to mirror acceptance under `G`,
single-claim acceptance, and the `StarkVerifier::verify_batch` sub-derivation, it exposes the
child sub-derivation's oracle trace `log' <:+: log` covering both
`(verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2` and
`(verifyBatchBytesCoreGWithLog G 1 kb cb (encodeProof (pinOf kb) B)).2`. -/
def ChildFactsG (R : RepIface) (G : ByteOracleFn) (kb cb : List UInt8) (B : BatchProof)
    (cB : Call F) (log : List V6Entry) : Prop :=
  verifyBatchBytesCoreG G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
    (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).ok = 1 ∧
    (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧ R.BatchOk (pinOf kb) B ∧
    ∃ (sysV bv r : SourceValue F) (h' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
      cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem (WireBridge.ofBytes kb)).val sysV ∧
      R.RepBatch cB.heap B bv ∧
      ObsFnV6 W G verifyBatchName cB.args cB.heap r h' cs' log' ∧
      FieldArgsBounded cs' callBound ∧
      log' <:+: log ∧
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1
          (readSystem (WireBridge.ofBytes kb)).val B).2, e ∈ log') ∧
      (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
          (WireBridge.ofBytes (R.encodeProof (pinOf kb) B))).2, e ∈ log')

/-- Oracle-parametric twin of `Refine.Aggr.CheckOk`. -/
def CheckOkG (R : RepIface) (G : ByteOracleFn) (dV dA : Addr64)
    (cs : List (Call F)) (log : List V6Entry) (j : Nat) : Prop :=
  ∃ (cK cC cB : Call F) (kb cb : List UInt8) (B : BatchProof),
    lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
    nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
    nextCall verifyBatchName cs j = some cB ∧ batchArg R cB = some B ∧
    ChildFactsG R G kb cb B cB log ∧
    (b2m16Addr kb = dV ∨ b2m16Addr kb = dA ∨
      ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
        cE.name = dynLinkName)

/-- Every child check in `cs` accepts its child under `G`, with its sub-log embedded in `log`. -/
def GoodG (R : RepIface) (G : ByteOracleFn) (dV dA : Addr64)
    (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → CheckOkG R G dV dA cs log j

/-- Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` satisfying `P` reads an
144-byte allowed blob whose packed B2M16 digest is its first public input, and satisfies `GoodG`. -/
def IxAggrGoodGOn (R : RepIface) (G : ByteOracleFn) (P : TracePred) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry},
    ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log →
    FieldArgsBounded cs callBound → P cs log →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      GoodG R G (allowedV64 blob) (allowedA64 blob) cs log

/-- Oracle-parametric twin of `Refine.Aggr.IxAggrGood R`. -/
def IxAggrGoodG (R : RepIface) (G : ByteOracleFn) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry},
    ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log →
    FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      GoodG R G (allowedV64 blob) (allowedA64 blob) cs log

theorem ChildFactsG.mono_log {R : RepIface} {G : ByteOracleFn} {kb cb : List UInt8}
    {B : BatchProof} {cB : Call F} {log₁ log₂ : List V6Entry}
    (h : ChildFactsG R G kb cb B cB log₁) (hinf : log₁ <:+: log₂) :
    ChildFactsG R G kb cb B cB log₂ := by
  obtain ⟨h1, h2, h3, h4, sysV, bv, r, h', cs', log', ha, hrs, hrb, hov, hfb, hli, hsub, hsubC⟩ := h
  exact ⟨h1, h2, h3, h4, sysV, bv, r, h', cs', log', ha, hrs, hrb, hov, hfb, hli.trans hinf,
    hsub, hsubC⟩

theorem CheckOkG.mono_log {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry} {j : Nat}
    (h : CheckOkG R G dV dA cs log₁ j) (hinf : log₁ <:+: log₂) :
    CheckOkG R G dV dA cs log₂ j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7.mono_log hinf, h8⟩

theorem GoodG.mono_log {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry}
    (h : GoodG R G dV dA cs log₁) (hinf : log₁ <:+: log₂) :
    GoodG R G dV dA cs log₂ :=
  fun j c hc hn => (h j c hc hn).mono_log hinf

theorem CheckOkG.append_left {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat} (hj : j < l.length)
    (h : CheckOkG R G dV dA l log j) : CheckOkG R G dV dA (l ++ r) log j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, ?_, h2, nextCall_append_left hj h3, h4,
    nextCall_append_left hj h5, h6, h7, ?_⟩
  · rw [lastCall_append_left hj.le]; exact h1
  · rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr ⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hn⟩)

theorem CheckOkG.append_right {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat}
    (h : CheckOkG R G dV dA r log j) : CheckOkG R G dV dA (l ++ r) log (l.length + j) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, lastCall_append_right h1, h2,
    by rw [nextCall_append_right]; exact h3, h4,
    by rw [nextCall_append_right]; exact h5, h6, h7, ?_⟩
  rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr ⟨cE, lastCall_append_right hE, hn⟩)

theorem GoodG.append {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {l r : List (Call F)} {log : List V6Entry}
    (hl : GoodG R G dV dA l log) (hr : GoodG R G dV dA r log) :
    GoodG R G dV dA (l ++ r) log := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact (hl j c hc hn).append_left hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact (hr k c hc hn).append_right

theorem GoodG.nil (R : RepIface) (G : ByteOracleFn) (dV dA : Addr64)
    (log : List V6Entry) : GoodG R G dV dA [] log :=
  fun _ _ hc _ => by simp at hc

theorem GoodG.of_forall {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (h : ∀ c ∈ cs, c.name ≠ avcName) :
    GoodG R G dV dA cs log :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

theorem GoodG.cons {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {c : Call F} {cs : List (Call F)} {log : List V6Entry}
    (hc : c.name ≠ avcName) (h : GoodG R G dV dA cs log) : GoodG R G dV dA (c :: cs) log := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact GoodG.append (GoodG.of_forall (by simpa using hc)) h

private theorem goodG_of_inner {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (h : InnerSeg cs) : GoodG R G dV dA cs log :=
  GoodG.of_forall fun c hc he => avcName_not_inner (he ▸ h c hc)

private theorem goodG_of_split {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ∀ x ∈ post, x.name ≠ avcName)
    (hok : CheckOkG R G dV dA (pre ++ c :: post) log pre.length) :
    GoodG R G dV dA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hx
    exact absurd hn (hpost x (List.mem_of_getElem? hx))

private theorem goodG_of_split' {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : GoodG R G dV dA post log)
    (hok : CheckOkG R G dV dA (pre ++ c :: post) log pre.length) :
    GoodG R G dV dA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · obtain ⟨k, rfl⟩ : ∃ k, j = (pre ++ [c]).length + k := ⟨j - pre.length - 1, by simp; omega⟩
    have hl : pre ++ c :: post = (pre ++ [c]) ++ post := by simp
    rw [hl] at hx ⊢
    rw [List.getElem?_append_right (by omega),
      show (pre ++ [c]).length + k - (pre ++ [c]).length = k by omega] at hx
    exact (hpost k x hx hn).append_right

private theorem core_log_subset_of_steps {G : ByteOracleFn} {kb cb pb : List UInt8}
    {B : BatchProof} {log' : List V6Entry}
    (hsys : (readSystem (WireBridge.ofBytes kb)).ok = 1)
    (hcok : (readClaims (WireBridge.ofBytes cb)).ok = 1)
    (hrt : readBatchProof (pinOf kb) (WireBridge.ofBytes pb) = ⟨1, B, .nil⟩)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1
        (readSystem (WireBridge.ofBytes kb)).val B).2, e ∈ log') :
    ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes pb)).2, e ∈ log' := by
  intro e he
  dsimp only [pinOf] at hrt
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hcok hrt] at he
  exact hsub e he

/-! ## Section 5: Segments, Shapes, Dynamic Link, and `ix_aggr_goodG` -/

/-- **`StarkVerifier::verify_batch_at(sys, idx, len, claims)`** under `ObsFnV6 W G`. -/
theorem verify_batch_at_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {sysV idx len claimsV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList} {y : U64ListList}
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sysV, idx, len, claimsV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsys : (readSystem kb).ok = 1) (hrs : R.RepSys h (readSystem kb).val sysV)
    (hy : RepU64ListList h y claimsV) :
    Heap.Extends h h' ∧ ∃ (cB : Call F) (B : BatchProof),
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims y = 1 ∧
      ∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧
        ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
        FieldArgsBounded cs' callBound ∧
        log' <:+: log ∧
        (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log') := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ob with
    ⟨m3, cs2, lg2, vpin, m1, cs1, lg1, batch, stop, vsum, found, m4, cs3, lg3,
      vas, m5, cs4, lg4, evp, evr, -, -, evv, eva, -, -, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have evp0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evp).1
  have evr0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evr).1
  have eva0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) eva).1
  obtain ⟨rfl, rfl⟩ := L.sys_pinning evp0.erase hrs
  obtain ⟨e2, bv, stop', B, hbt, hok, hrb⟩ :=
    L.read_batch evr0 (hb.mono fun x hx => by simp [hx]) hsys
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbt
  obtain ⟨rfl, rfl⟩ := hbt
  have hrs2 := L.repSys_mono e2 hrs
  have hinf3 : lg3 <:+: lg1 ++ (lg2 ++ (lg3 ++ lg4)) := by solve_log_infix
  have hfb3 : FieldArgsBounded cs3 callBound := hb.mono fun x hx => by simp [hx]
  have hP3 : P cs3 lg3 := hmono (fun x hx => by simp [hx]) hinf3 hP
  obtain ⟨e3, hvokF, hrcF, hlog3⟩ := L.verify_batchG evv hfb3 hP3 hsys hrs2 hok hrb
  have hveq : verifyBatchWithFloorG G 1 (readSystem kb).val B =
      verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B :=
    verifyBatchWithFloorGF_eq_pureG_of_le hle (by omega)
  have hvok : (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 := by rw [hveq]; exact hvokF
  have hrc : RepU64ListList m4 (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims found := by
    rw [hveq]; exact hrcF
  obtain ⟨-, hasc, -⟩ :=
    L.assert_same_claims eva0.erase hrc (repU64ListList_mono (e2.trans e3) hy)
  have hl1 := obs_calls_mem_of_closed leafNames_closed evp0 (by decide +kernel)
  have hl2 := obs_calls_mem_of_closed leafNames_closed evr0 (by decide +kernel)
  refine ⟨e2.trans (e3.trans eva0.heap_extends),
    ⟨"StarkVerifier::verify_batch", [sysV, batch], m3⟩, B, ?_, ?_, hok, hvok, hasc,
    batch, _, _, _, _, rfl, hrs2, hrb, evv, hfb3, hinf3, hlog3 hle⟩
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl1 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl2 c hc)).2.2.2.1),
      List.find?_cons_of_pos (by simp [verifyBatchName])]
  · simp [batchArg, L.absBatch_of_rep hrb]

/-- **`Aggregation::aggr_verify_child(sys, key)`** under `ObsFnV6 W G`. -/
theorem verify_child_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {sysV keyV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsys : (readSystem kb).ok = 1) (hrs : R.RepSys h (readSystem kb).val sysV) :
    Heap.Extends h h' ∧ ∃ (cC cB : Call F) (cb : List UInt8) (B : BatchProof),
      cs.find? (·.name == readClaimsName) = some cC ∧ streamArg cC = some cb ∧
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      (readClaims (WireBridge.ofBytes cb)).ok = 1 ∧
      RepU64ListList h' (readClaims (WireBridge.ofBytes cb)).val r ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims
        (readClaims (WireBridge.ofBytes cb)).val = 1 ∧
      (∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧
        ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
        FieldArgsBounded cs' callBound ∧
        log' <:+: log ∧
        (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log')) ∧
      InnerSeg cs := by
  have hin : InnerSeg cs := fun c hc =>
    obsG_calls_mem_of_body innerNames_closed ob
      (body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_verify_child.lookup
        (by decide +kernel) _) c hc
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG rfl ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, lg3, m4, cs4, lg4, cv, restV, v6, m6, cs6, lg6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev30 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev3).1
  have ev40 := (obsFnV6_toObsFn_of_leafBody rfl ev4 (readClaims_body _)).1
  obtain ⟨e3, l, -, hs⟩ := L.read_byte_stream ev30 (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, cv', restV', rb, hv4, hrb, himp⟩ :=
    L.read_claims ev40 (hb.mono fun x hx => by simp [hx]) ⟨l, rfl, hs⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv4
  obtain ⟨rfl, rfl⟩ := hv4
  obtain rfl := repBytes_nil hrb ld5
  obtain ⟨hcok, hcrep⟩ := himp rfl
  have hinf6 : lg6 <:+: lg3 ++ (lg4 ++ lg6) := by solve_log_infix
  obtain ⟨e6, cB, B, hfind, hbatch, hok, hvok, hasc, bv, r', h'', cs', log', hargs, hrs6, hrb6,
    hev6, hb6, hli6, hsub6⟩ :=
    verify_batch_at_segG L hmono hle ev6 (hb.mono fun x hx => by simp [hx])
      (hmono (fun x hx => by simp [hx]) hinf6 hP) hsys
      (L.repSys_mono (e3.trans e4) hrs) hcrep
  have hl3 := obs_calls_mem_of_closed leafNames_closed ev30 (by decide +kernel)
  have hl4 := obs_calls_mem_of_body leafNames_closed ev40 (readClaims_body _)
  refine ⟨e3.trans (e4.trans e6), ⟨"StarkVerifier::read_claims", [v3], m3⟩, cB, l, B, ?_,
    by simp [streamArg, streamBytes_of_stream hs], ?_, hbatch, hcok,
    repU64ListList_mono e6 hcrep, hok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinf6, hsub6⟩, hin⟩
  · rw [List.find?_cons_of_neg (by simp [readClaimsName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.1),
      List.find?_cons_of_pos (by simp [readClaimsName])]
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl4 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]), hfind]

/-- **`Aggregation::aggr_load_sys(kind, dV, dA)`** under `ObsFnV6 W G` (oracle-free). -/
theorem load_sys_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P)
    {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    {vm aggr : Addr64} (hv : RepAddr64 h vm dv) (ha : RepAddr64 h aggr da)
    (ob : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cK : Call F) (kb : List UInt8),
      cs.reverse.find? (·.name == readSystemName) = some cK ∧ streamArg cK = some kb ∧
      (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧
      R.RepSys h' (readSystem (WireBridge.ofBytes kb)).val r ∧
      (b2m16Addr kb = vm ∨ b2m16Addr kb = aggr) ∧
      ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
  Refine.Aggr.load_sys_seg (rep := R.RepSys) L.read_system hv ha (load_observed ob) hb

private theorem only_claim_okG {G : ByteOracleFn} {cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {xss : U64ListList}
    (ev : ObsFnV6 W G "Aggregation::aggr_only_claim" [cv] h r h' cs log)
    (hrep : RepU64ListList h xss cv) : (AggregatePure.aggrOnlyClaim xss).ok = 1 :=
  Refine.Aggr.only_claim_ok (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev).1 hrep

/-- Assemble `InnerSeg` for `ObsFnG` sub-derivations. -/
local macro "inner_segG" : tactic =>
  `(tactic| repeat (first
    | exact InnerSeg.nil
    | refine InnerSeg.append ?_ ?_
    | refine InnerSeg.cons (by dsimp only; decide +kernel) ?_
    | exact innerSeg_of_obsG (by assumption) (by decide +kernel)))


/-- While working on subtraces, retain both pointer arguments and
specialize to full addresses at the enclosing entry. -/
private def ScopedG (R : RepIface) (G : ByteOracleFn) (v a : SourceValue F)
    (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∀ vm aggr, KeysAt v a vm aggr cs → GoodG R G vm aggr cs log

private theorem scoped_of_inner {R : RepIface} {G : ByteOracleFn} {v a : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry} (inner : InnerSeg cs) : ScopedG R G v a cs log :=
  fun _ _ _ => goodG_of_inner inner

private theorem realize {R : RepIface} {G : ByteOracleFn} {v a : SourceValue F}
    {h : Heap F} {vm aggr : Addr64} {cs : List (Call F)} {log : List V6Entry}
    (_v : RepAddr64 h vm v) (_a : RepAddr64 h aggr a)
    (keys : KeysAt v a vm aggr cs) (checked : ScopedG R G v a cs log) : GoodG R G vm aggr cs log :=
  checked vm aggr keys

private theorem check_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {kindV keyV dv da sysV vc voc : SourceValue F} {h mls mvc moc : Heap F}
    {csL csV csO rest : List (Call F)} {lgL lgV lgO log : List V6Entry}
    (evL : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h sysV mls csL lgL)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] mls vc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vc] mvc voc moc csO lgO)
    (hbL : FieldArgsBounded csL callBound) (hbV : FieldArgsBounded csV callBound)
    (hPV : P csV lgV) (hinfV : lgV <:+: log) (hrest : InnerSeg rest) :
    ScopedG R G dv da (⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: (csL ++
      ⟨"Aggregation::aggr_verify_child", [sysV, keyV], mls⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)))) log := by
  intro vm aggr keys
  obtain ⟨hv, ha⟩ := keys ⟨loadSysName, [kindV, dv, da], h⟩ List.mem_cons_self rfl
  obtain ⟨-, cK, kb, hK, hkb, hsys, hrs, hpin, hallL⟩ := load_sys_segG L hv ha evL hbL
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩, hinV⟩ :=
    verify_child_segG L hmono hle evV hbV hPV hsys hrs
  have hone := only_claim_okG evO hcrep
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  refine goodG_of_split (pre := ⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: csL)
    ?_ ?_ ?_
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [avcName]
    · rcases hallL x hx with hl | hl
      · exact (ne_of_leaf hl).1
      · rw [hl]; decide
  · intro x hx
    have hin : InnerSeg (csV ++ ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)) :=
      hinV.append (InnerSeg.cons (by dsimp only; decide +kernel) (hinO.append hrest))
    intro he
    exact avcName_not_inner (he ▸ hin x hx)
  · refine ⟨cK, cC, cB, kb, cb, B, ?_, hkb, ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCoreG_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
          core_log_subset_of_steps hsys hcok (L.roundtrip hbok) hsub6⟩⟩, ?_⟩
    · rw [lastCall_split, List.reverse_cons]
      exact find?_append_some hK
    · rw [nextCall_split]
      exact find?_append_some hC
    · rw [nextCall_split]
      exact find?_append_some hB
    · rcases hpin with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)

private theorem cced_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {kindV keyV dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_child_check_env_digest"
      [kindV, keyV, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_check_env_digest».obsG rfl ob <;>
    subst_vars <;>
  · refine check_goodG L hmono hle (by assumption) (by assumption) (by assumption)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx])
      ?_ ?_ (by inner_segG)
    · exact hmono (fun x hx => by simp [hx]) (by solve_log_infix) hP
    · solve_log_infix

private theorem goodG_append_fab {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {dV dA : SourceValue F} {l r : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P)
    (hb : FieldArgsBounded (l ++ r) callBound) (hP : P (l ++ r) log)
    (hl : FieldArgsBounded l callBound → P l log → ScopedG R G dV dA l log)
    (hr : FieldArgsBounded r callBound → P r log → ScopedG R G dV dA r log) :
    ScopedG R G dV dA (l ++ r) log :=
  fun vm aggr keys => GoodG.append
    (hl (hb.mono fun _ h => List.mem_append_left _ h)
      (hmono (fun _ h => List.mem_append_left _ h) List.infix_rfl hP) vm aggr
      (keys.subset (fun _ h => List.mem_append_left _ h)))
    (hr (hb.mono fun _ h => List.mem_append_right _ h)
      (hmono (fun _ h => List.mem_append_right _ h) List.infix_rfl hP) vm aggr
      (keys.subset (fun _ h => List.mem_append_right _ h)))

private theorem goodG_cons_fab {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {dV dA : SourceValue F} {n : String} {args : List (SourceValue F)} {h : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P)
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound) (hP : P (⟨n, args, h⟩ :: cs) log)
    (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → P cs log → ScopedG R G dV dA cs log) :
    ScopedG R G dV dA (⟨n, args, h⟩ :: cs) log :=
  fun vm aggr keys => GoodG.cons hn
    (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm)
      (hmono (fun _ hm => List.mem_cons_of_mem _ hm) List.infix_rfl hP) vm aggr
      (keys.subset (fun _ h => List.mem_cons_of_mem _ h)))

private theorem goodG_of_sub {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {dV dA : SourceValue F} {cs : List (Call F)} {lg log : List V6Entry}
    (hmono : TracePredMono P) (hP : P cs log)
    (hg : P cs lg → ScopedG R G dV dA cs lg) (hinf : lg <:+: log) :
    ScopedG R G dV dA cs log :=
  fun vm aggr keys => (hg (hmono (fun _ hx => hx) hinf hP) vm aggr keys).mono_log hinf

local macro "good_segG_cced" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact fun _ _ _ => GoodG.nil _ _ _ _ _)
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => cced_goodG $L $hm $hle (by assumption) hb' hPs)
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact scoped_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem child_range_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {key dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_child_range" [key, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_range».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG_cced L, hmono, hle, hb, hP, log

private theorem bridge_cert_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {sp bd cc dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_bridge_cert"
      [sp, bd, cc, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_bridge_cert».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG_cced L, hmono, hle, hb, hP, log

local macro "good_segG" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact fun _ _ _ => GoodG.nil _ _ _ _ _)
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => cced_goodG $L $hm $hle (by assumption) hb' hPs)
          (by try subst $lg; solve_log_infix))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => child_range_goodG $L $hm $hle (by assumption) hb' hPs)
          (by try subst $lg; solve_log_infix))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => bridge_cert_goodG $L $hm $hle (by assumption) hb' hPs)
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact scoped_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem wrap_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_wrap" [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_wrap».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem pair_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem pair_structural_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_pair_structural"
      [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair_structural».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem discharge_binding_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_binding"
      [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_binding».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem cross_binding_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_cross_binding"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_cross_binding».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem catalog_join_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_catalog_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_join».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

set_option maxHeartbeats 4000000 in
private theorem discharge_eval_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_eval"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_eval».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem range_join_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_range_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_join».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem range_root_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_range_root"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : ScopedG R G dv da cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_root».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem ext_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da : SourceValue F} {dargs : List (SourceValue F)} {h0 : Heap F}
    {sidx slen vb va sys srest venv vvc voc : SourceValue F}
    {h m1 m2 m7 menv mvc moc : Heap F}
    {cs1 cs2 cs7 csE csV csO post : List (Call F)}
    {lg1 lg2 lg7 lgE lgV lgO log : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 1, sidx, slen] h vb m1 cs1 lg1)
    (evA : ObsFnV6 W G "B2M16::bytes_to_addr" [vb] m1 va m2 cs2 lg2)
    (evS : ObsFnV6 W G "SystemDeserialize::read_system" [vb] m2 (.tuple [sys, srest]) m7 cs7 lg7)
    (ld : loadValue m7 srest =
      .ok (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []))
    (evE : ObsFnV6 W G "Aggregation::aggr_assert_security_envelope" [sys] m7 venv menv csE lgE)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sys, .field 0] menv vvc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vvc] mvc voc moc csO lgO)
    (hb1 : FieldArgsBounded cs1 callBound) (hbV : FieldArgsBounded csV callBound)
    (hPV : P csV lgV) (hinfV : lgV <:+: log) (hpost : ScopedG R G dv da post log) :
    ScopedG R G dv da (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
      ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) log := by
  have ev10 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev1).1
  have evS0 := (obsFnV6_toObsFn_of_leafBody rfl evS (readSystem_body _)).1
  obtain ⟨e1, l, -, hs⟩ := L.read_byte_stream ev10 hb1
  have hs2 := Aiur.Library.Bytes.repByteStream_heapMono₂ _ (obsFnG_v6_heap_extends evA) hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ := L.read_system evS0.erase ⟨l, rfl, hs2⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hsys, hrs⟩ := himp rfl
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩, hinV⟩ :=
    verify_child_segG L hmono hle evV hbV hPV hsys
      (L.repSys_mono (obsFnG_v6_heap_extends evE) hrs)
  have hone := only_claim_okG evO hcrep
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  have l1 := obs_calls_mem_of_closed leafNames_closed ev10 (by decide +kernel)
  have l2 : ∀ c ∈ cs2, c.name ∈ bytesToAddrClosedNames :=
    obsG_calls_mem_of_closed bytesToAddrClosedNames_closed evA (by decide +kernel)
  have l7 := obs_calls_mem_of_body leafNames_closed evS0 (readSystem_body _)
  have lE := obsG_calls_mem_of_body leafNames_closed evE (envelope_body _)
  have hsplit :
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
        ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) =
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE)))) ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ ::
        (csV ++ ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post)) := by
    simp [List.append_assoc]
  intro vm aggr keys
  have tailOK : GoodG R G vm aggr post log := hpost vm aggr
    (keys.subset (fun _ hx => by simp [hx]))
  rw [hsplit]
  refine goodG_of_split' (pre := ⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE))))
    ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | rfl | hx | rfl | hx | rfl | hx
    · simp [avcName]
    · simp [avcName]
    · exact (ne_of_leaf (l1 x hx)).1
    · simp [avcName]
    · exact fun he => not_mem_bytesToAddrClosedNames.1 (he ▸ l2 x hx)
    · simp [avcName]
    · exact (ne_of_leaf (l7 x hx)).1
    · simp [avcName]
    · exact (ne_of_leaf (lE x hx)).1
  · exact (goodG_of_inner hinV).append
      (GoodG.cons (by simp [avcName]) ((goodG_of_inner hinO).append tailOK))
  · refine ⟨⟨"SystemDeserialize::read_system", [vb], m2⟩, cC, cB, l, cb, B, ?_,
      by simp [streamArg, streamBytes_of_stream hs2], ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCoreG_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
          core_log_subset_of_steps hsys hcok (L.roundtrip hbok) hsub6⟩⟩,
      Or.inr (Or.inr ⟨⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩, ?_, rfl⟩)⟩
    · rw [lastCall_split]
      have hE := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (lE c hc)).2.1
      have h7 := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (l7 c hc)).2.1
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons, hE, h7]
      simp [readSystemName]
    · rw [nextCall_split]; exact find?_append_some hC
    · rw [nextCall_split]; exact find?_append_some hB
    · rw [lastCall_split]
      have n1 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l1 c hc)).2.2.2.2.1,
          (ne_of_leaf (l1 c hc)).2.2.2.2.2⟩
      have n2 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by
          simpa using ⟨fun he => not_mem_bytesToAddrClosedNames.2.1 (he ▸ l2 c hc),
            fun he => not_mem_bytesToAddrClosedNames.2.2 (he ▸ l2 c hc)⟩
      have n7 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l7 c hc)).2.2.2.2.1,
          (ne_of_leaf (l7 c hc)).2.2.2.2.2⟩
      have nE := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (lE c hc)).2.2.2.2.1,
          (ne_of_leaf (lE c hc)).2.2.2.2.2⟩
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
        n1, n2, n7, nE]
      simp [loadSysName, dynLinkName]

private theorem goodG_of_fab_sub {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {dv da : SourceValue F} {sub cs : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P) (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsub : ∀ x ∈ sub, x ∈ cs)
    (h : FieldArgsBounded sub callBound → P sub log → ScopedG R G dv da sub log) :
    ScopedG R G dv da sub log :=
  h (hb.mono hsub) (hmono hsub List.infix_rfl hP)

private theorem dynamic_link_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ScopedG R G dv da (⟨"Aggregation::aggr_dynamic_link", [dv, da, vi, ai, ad, od], h⟩ :: cs) log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_dynamic_link».obsG rfl ob <;>
    try subst cs
  · apply ext_goodG L hmono hle
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hmono (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))))))))
        (by try subst log; solve_log_infix) hP
    · try subst log; solve_log_infix
    · exact scoped_of_inner (by inner_segG)
  · apply ext_goodG L hmono hle
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hmono (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))))))))
        (by try subst log; solve_log_infix) hP
    · try subst log; solve_log_infix
    · refine goodG_of_fab_sub hmono hb hP
        (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_append_right _ hx))))))))))))
        fun hpost hPpost => ?_
      good_segG L, hmono, hle, hpost, hPpost, log

private theorem goodG_of_sub_dyn {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {dV dA : SourceValue F} {c : Call F} {cs : List (Call F)} {lg log : List V6Entry}
    (hmono : TracePredMono P) (hP : P (c :: cs) log)
    (hg : P cs lg → ScopedG R G dV dA (c :: cs) lg) (hinf : lg <:+: log) :
    ScopedG R G dV dA (c :: cs) log :=
  fun vm aggr keys =>
    (hg (hmono (fun _ hx => List.mem_cons_of_mem _ hx) hinf hP) vm aggr keys).mono_log hinf

local macro "good_segG_entry" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact fun _ _ _ => GoodG.nil _ _ _ _ _)
    | (intro hb' hP';
        exact goodG_of_sub_dyn $hm hP'
          (fun hPs => dynamic_link_goodG $L $hm $hle (by assumption)
            (hb'.mono fun _ h => List.mem_cons_of_mem _ h) hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => wrap_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP' (fun hPs => pair_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => pair_structural_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => discharge_binding_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => cross_binding_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => catalog_join_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => discharge_eval_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => range_join_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => range_root_goodG $L $hm $hle (by assumption) hb' hPs)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro _ _; exact scoped_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

set_option maxHeartbeats 16000000 in
/-- Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` satisfying a downward-closed
trace predicate `P` checks every child against the allowed blob's digests, with each child's
`verify_batch` sub-log embedded as an infix of the parent log. -/
theorem ix_aggr_goodG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64) :
    IxAggrGoodGOn R G P := by
  intro ad od r h cs log ob hb hP
  generalize hlogAmb : log = logAmb at hP ⊢
  replace hlogAmb : log <:+: logAmb := hlogAmb ▸ List.infix_rfl
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obsG rfl ob
  all_goals
    rename_i m _ _ calls slog _ _ alen stream hash pack digest addr1 idx1 addr2 idx2 _ vi ai
      _ _ _ hintStream hintRead _ hintToField shape trace hlog
    subst alen
    obtain ⟨blob, size, pinned, vRep, aRep, _, _, _, _⟩ :=
      entry_blobG stream hash pack addr1 idx1 addr2 idx2 vi ai
    have ext := (obsFnG_v6_heap_extends hintStream).trans
      ((obsFnG_v6_heap_extends hintRead).trans (obsFnG_v6_heap_extends hintToField))
    have hv := vRep.mono ext
    have ha := aRep.mono ext
    have controller := keys_of_observationG hv ha shape
    subst cs log
    refine ⟨blob, size, digest.symm.trans pinned, realize hv ha ?_ ?_⟩
    · repeat first
        | exact controller
        | refine keys_cons (by decide +kernel) ?_
        | refine keys_append ?_ ?_
        | exact keys_header (by assumption) (by decide +kernel)
    · good_segG_entry L, hmono, hle, hb, hP, hlogAmb

/-- **Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` checks its children
against the digests the allowed blob pins**, exposing each child's sub-log as an infix of `log`. -/
theorem ix_aggr_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64) : IxAggrGoodG R G :=
  fun ob hb => ix_aggr_goodG_on (L.toOn (fun _ _ => True)) (fun _ _ _ => trivial) hle ob hb trivial

/-! ## Section 6: Headline Child Acceptance and Weak Acceptance -/

/-- Oracle-parametric twin of `IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit`. -/
def ChildAcceptedInCircuitG (G : ByteOracleFn) (dV dA : Digest32Words)
    (n : Ix.Cert.Aggr.Recursion.ByteNode) : Prop :=
  ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

/-- Oracle-parametric twin of `Refine.Aggr.CoreAccepted`. -/
def CoreAcceptedG (G : ByteOracleFn) (n : ByteArray × ByteArray × ByteArray) : Prop :=
  verifyBatchBytesCoreG G 1
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

/-- Both full key addresses are compared in the executed loader. The
core and its recorded calls concern the same decoded child. -/
def PinnedChildG64 (G : ByteOracleFn) (blob : List UInt8)
    (n : Ix.Cert.Aggr.Recursion.ByteNode) (childLog : List V6Entry) : Prop :=
  (b2m16Addr n.1.data.toList = allowedV64 blob ∨ b2m16Addr n.1.data.toList = allowedA64 blob) ∧
  CoreAcceptedG G n ∧
  (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)

private theorem checkOkG_child_accepted {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} {j : Nat}
    (hok : CheckOkG R G dV dA cs log j) :
    ∃ (kb cb : List UInt8) (B : BatchProof) (childLog : List V6Entry),
      childAt R cs j = (kb, cb, R.encodeProof (pinOf kb) B) ∧
      childLog <:+: log ∧
      verifyBatchBytesCoreG G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
      (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
          (WireBridge.ofBytes (R.encodeProof (pinOf kb) B))).2, e ∈ childLog) ∧
      (b2m16Addr kb = dV ∨ b2m16Addr kb = dA ∨
        ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
          cE.name = dynLinkName) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6,
    ⟨hcore, -, -, -, sysV, bv, r', h', cs', log', -, -, -, -, -, hli, -, hsubC⟩, hpin⟩ := hok
  exact ⟨kb, cb, B, log', by simp [childAt, h1, h2, h3, h4, h5, h6], hli, hcore, hsubC, hpin⟩

private theorem children_acceptedG_of_goodG {R : RepIface} {G : ByteOracleFn}
    {blob : List UInt8} {cs : List (Call F)} {log : List V6Entry}
    (hgood : GoodG R G (allowedV64 blob) (allowedA64 blob) cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let n := childDec R cs i
      ∃ childLog : List V6Entry, childLog <:+: log ∧
        (PinnedChildG64 G blob n childLog ∨
          (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
            (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List n.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List n.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  intro i hi
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨kb, cb, B, childLog, hchild, hli, hcore, hlogC, hpin⟩ :=
    checkOkG_child_accepted (hgood j c hc (by simpa using hn))
  have hdec : childDec R cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, hchild]
  dsimp only
  rw [hdec]
  have hcore' : verifyBatchBytesCoreG G 1 (CompressWrapSpec.ofUInt8List kb)
      (CompressWrapSpec.ofUInt8List cb)
      (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B)) = 1 := by
    simpa only [ofUInt8List_eq_ofBytes] using hcore
  have hlogC' : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (CompressWrapSpec.ofUInt8List kb)
      (CompressWrapSpec.ofUInt8List cb)
      (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ childLog := by
    simpa only [ofUInt8List_eq_ofBytes] using hlogC
  have hallChild : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List kb)
        (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ childLog :=
    fun kind dV dA _ he => hlogC' _ (aggrVerifyChildBytesGWithLog_snd_subset kind dV dA _ _ _ he)
  refine ⟨childLog, hli, ?_, hallChild, fun kind dV dA _ he => hli.subset (hallChild kind dV dA _ he)⟩
  rcases hpin with hV | hA | hE
  · exact Or.inl ⟨Or.inl (by simpa using hV), by simpa [CoreAcceptedG] using hcore', hlogC'⟩
  · exact Or.inl ⟨Or.inr (by simpa using hA), by simpa [CoreAcceptedG] using hcore', hlogC'⟩
  · right
    obtain ⟨cE, hE, hEn⟩ := hE
    exact ⟨⟨j, cE, hidx, hE, hEn⟩, by simpa [CoreAcceptedG] using hcore', hlogC'⟩

/-- **The children of an accepting `ix_aggr` execution under `ObsFnV6 W G` are accepted**, with
each child's query log extracted directly as an infix `childLog <:+: log` of the parent execution. -/
theorem ix_aggr_children_acceptedG_on {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    (hG : IxAggrGoodGOn R G P)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          (PinnedChildG64 G blob n childLog ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb hP
  exact ⟨blob, hlen, harg, children_acceptedG_of_goodG hgood⟩

/-- Oracle-parametric twin of `Refine.Aggr.ix_aggr_children_accepted`. -/
theorem ix_aggr_children_acceptedG {R : RepIface} {G : ByteOracleFn}
    (hG : IxAggrGoodG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          (PinnedChildG64 G blob n childLog ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb
  exact ⟨blob, hlen, harg, children_acceptedG_of_goodG hgood⟩

private theorem checkOkG_of_goodG {R : RepIface} {G : ByteOracleFn} {dV dA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (hgood : GoodG R G dV dA cs log) {i : Nat}
    (hi : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length) :
    ∃ (cB : Call F) (kb cb : List UInt8) (B : BatchProof),
      childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) ∧
      ChildFactsG R G kb cb B cB log := by
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, -⟩ := hgood j c hc (by simpa using hn)
  exact ⟨cB, kb, cb, B, by simp [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6], h7⟩

private theorem children_weakAcceptedG_of_goodG {R : RepIface} {G : ByteOracleFn}
    {dV dA : Addr64} {ad od r : SourceValue F} {h : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hgood : GoodG R G dV dA cs log)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV' dA',
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV' dA',
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV' dA',
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV' dA'
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  intro i hi
  obtain ⟨cB, kb, cb, B, hdec, hcore, hone, hsys, hbok, sysV, bv, r', h', cs', log', hargs,
    hrs, hrb, hvb, hvbb, hli, -, hsubC⟩ := checkOkG_of_goodG hgood hi
  dsimp only
  rw [hdec]
  have hlogChild : ∀ kind dV' dA',
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ log' := by
    intro kind dV' dA' e he
    have heC := aggrVerifyChildBytesGWithLog_snd_subset kind dV' dA' _ _ _ he
    simp only [ofUInt8List_eq_ofBytes] at heC
    exact hsubC e heC
  have hlogParent : ∀ kind dV' dA',
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ log :=
    fun kind dV' dA' e he => hli.subset (hlogChild kind dV' dA' e he)
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    log', hli, hlogChild, hlogParent,
    fun kind dV' dA' => obsFnG_v6_callsLogged_of_subset ob (hlogParent kind dV' dA'),
    fun k hk hkey hunseg hwt hbounds hclaim => ?_⟩
  rw [hargs] at hvb
  have hrest := W'.verify_batch_rest hvb hvbb hsys hrs hbok hrb k hk hkey
  refine hChildWeak (dV := keyDigest kb) (dA := keyDigest kb) ⟨0, ?_⟩ (by simpa using hone) rfl
    hk hkey hunseg hwt hbounds (by simpa using hclaim) hrest
  simp only [aggrVerifyChildBytesG, beq_self_eq_true, ↓reduceIte, ofUInt8List_eq_ofBytes]
  rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = keyDigest kb from rfl,
    digestWordsEqNat_self]
  simpa using hcore

/-- Weak pinned acceptance of every decoded child under `IxAggrGoodGOn R G P`, together with
per-child sub-log inclusion and `CallsLogged` against the parent execution's oracle log. -/
theorem ix_aggr_children_weakAcceptedG_on {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    (hG : IxAggrGoodGOn R G P)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨_, -, -, hgood⟩ := hG ob hb hP
  exact children_weakAcceptedG_of_goodG ob hgood hChildWeak W'

/-- Oracle-parametric twin of `Refine.Aggr.ix_aggr_children_weakAccepted`, additionally yielding
per-child sub-log inclusion and `CallsLogged` against the parent `ix_aggr` oracle log. -/
theorem ix_aggr_children_weakAcceptedG {R : RepIface} {G : ByteOracleFn}
    (hG : IxAggrGoodG R G)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨_, -, -, hgood⟩ := hG ob hb
  exact children_weakAcceptedG_of_goodG ob hgood hChildWeak W'

/-- Composed vertical slice from `SliceLeavesGOn` (`Refine.Aggr.Final.children_accepted` twin). -/
theorem children_acceptedG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          (PinnedChildG64 G blob n childLog ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) :=
  ix_aggr_children_acceptedG_on (ix_aggr_goodG_on L hmono hle) ob hb hP

/-- Composed vertical slice from `SliceLeavesG` (`Refine.Aggr.Final.children_accepted` twin). -/
theorem children_acceptedG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          (PinnedChildG64 G blob n childLog ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) :=
  ix_aggr_children_acceptedG (ix_aggr_goodG L hle) ob hb

/-- Composed weak vertical slice from `SliceLeavesGOn` (`Refine.Aggr.Final.children_weakAccepted`
twin). -/
theorem children_weakAcceptedG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  ix_aggr_children_weakAcceptedG_on (ix_aggr_goodG_on L hmono hle) hChildWeak W' ob hb hP

/-- Composed weak vertical slice from `SliceLeavesG` (`Refine.Aggr.Final.children_weakAccepted`
twin). -/
theorem children_weakAcceptedG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  ix_aggr_children_weakAcceptedG (ix_aggr_goodG L hle) hChildWeak W' ob hb

/-! ## Section 7: Direct Child-Verifier Observation (`FixedVerifier` Lift) -/

/-- Oracle-parametric twin of `Refine.Aggr.ChildBatch`, recording query-log inclusion into `log`
whenever `fuel ≤ 64`. -/
def ChildBatchGF (G : ByteOracleFn) (fuel : Nat) (kb cb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  let k := WireBridge.ofBytes kb.data.toList
  let c := WireBridge.ofBytes cb.data.toList
  (readClaims c).ok = 1 ∧ RepU64ListList h (readClaims c).val r ∧
  ∃ (B : BatchProof) (pb : ByteArray),
    Refine.ProofDes.BatchProofOk (readSystem k).val.params.pinning B ∧
    (verifyBatchWithFloorGF G fuel 1 (readSystem k).val B).ok = 1 ∧
    assertSameClaims (batchClaims B.headers) (readClaims c).val = 1 ∧
    readBatchProof (readSystem k).val.params.pinning (WireBridge.ofBytes pb.data.toList) =
      { ok := 1, val := B, rest := .nil } ∧
    verifyBatchBytesCoreGF G fuel 1 k c (WireBridge.ofBytes pb.data.toList) = 1 ∧
    (fuel ≤ 64 →
      ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 k c (WireBridge.ofBytes pb.data.toList)).2, e ∈ log)

/-- Oracle-parametric twin of `Refine.Aggr.ChildObserved`. -/
def ChildObservedGF (G : ByteOracleFn) (fuel : Nat) (kb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
    RepU64ListList h (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
    (cb.size < 2 ^ 35 → ChildBatchGF G fuel kb cb h r log)

/-- Oracle-parametric twin of `Refine.Aggr.verify_child_observedF`. -/
theorem verify_child_observedGF {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (V : VerifyBatchAtLeafG G fuel P) (hmono : TracePredMono P)
    {kb : ByteArray} {sv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (WireBridge.ofBytes kb.data.toList)).val sv)
    (hsamp : P cs log) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG rfl ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, lg3, m4, cs4, lg4, cv, restV, v6, m6, cs6, lg6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev30 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev3).1
  have ev40 := (obsFnV6_toObsFn_of_leafBody rfl ev4 (readClaims_body _)).1
  obtain ⟨e3, l, hl, hs⟩ := Refine.Outer.read_byte_stream_bounded ev30
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, hc, cv', restV', ht, hrep, hr⟩ :=
    read_claims_refines_lax ev40 (show RepBytes m3 (WireBridge.ofBytes l) v3 from ⟨l, rfl, hs⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have hnil := nil_of_load hr ld5
  have ext := obsFnG_v6_heap_extends ev6
  have hout := repU64ListList_mono ext hrep
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨e3.trans (e4.trans ext), cb, hsize ▸ hl, by rw [heq]; exact hc,
    by rw [heq]; exact hnil, by rw [heq]; exact hout, ?_⟩
  intro small
  rw [hsize] at small
  have hcl := Refine.SysDes.readClaims_of_lax hc hnil small
  have hct := claimsTotalOk_of_readClaimsLax hc hnil small
  obtain ⟨hsok, hood, hs2, htl, hcap⟩ := readSystem_extra_ok hsys
  obtain ⟨i, rfl⟩ : ∃ i, idx = .field i := by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ev6 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hadd, _⟩
    cases idx <;> simp [evalBinOp] at hadd ⊢
  have hinf6 : lg6 <:+: lg3 ++ (lg4 ++ lg6) := by solve_log_infix
  obtain ⟨-, -, B, hw, hv, hsame, hlogB⟩ := V.verify_batch_atG
    (Refine.repSys_mono (e3.trans e4) hrs) hsok hood hs2 htl hcap hrep hct ev6
    (hb.mono fun x hx => by simp [hx]) (hmono (fun x hx => by simp [hx]) hinf6 hsamp)
  rw [← hcl] at hc hct hsame hout
  obtain ⟨pb, hrb, hbv⟩ := verifyBatchBytesCoreGF_of_accept hsys hc hw hv hsame hct.toShort
  rw [verifyBatchWithFloorGF_claims_eq hv] at hsame
  unfold ChildBatchGF
  rw [heq]
  refine ⟨hc, hout, B, pb, hw, hv, hsame, hrb, hbv, fun hle e he => ?_⟩
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hc hrb] at he
  exact hinf6.subset (hlogB hle e he)

/-- Single-claim length specialization (`Refine.Aggr.ChildObserved.single` twin). -/
theorem ChildObservedGF.single {G : ByteOracleFn} {fuel : Nat} {kb : ByteArray}
    {h : Heap F} {r : SourceValue F} {log : List V6Entry}
    (seen : ChildObservedGF G fuel kb h r log) :
    ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      ∀ c, (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = .cons c .nil →
        u64ListLen c ≤ 18 →
          cb.size = 16 + 8 * u64ListLen c ∧ ChildBatchGF G fuel kb cb h r log := by
  obtain ⟨cb, size, ok, rest, rep, batch⟩ := seen
  refine ⟨cb, size, ok, rest, rep, fun c one width => ?_⟩
  have len : cb.size = 16 + 8 * u64ListLen c := by
    simpa only [Array.length_toList, ByteArray.size] using
      Refine.Aggr.single_claim_length ok rest one
  exact ⟨len, batch (by omega)⟩

/-! ## Section 8: Fixed-Key Dispatch Lift (`FixedDispatchG`) -/

private theorem transferFixedLeafG {s : Source F} {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (mem : name ∈ Refine.Aggr.FixedDispatch.leafHelpers)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFnV6 W G name args h r h' cs log :=
  obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob

private theorem transferFixedSourceG {s : Source F} {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (mem : name ∈ Refine.StarkVerifier.FixedSource.roots)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFnV6 W G name args h r h' cs log :=
  obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.BatchObs`, tracking the sub-log
`bl <:+: log` of `FixedIxvmKey::verify_batch_at_fixed`. -/
def BatchObsG (s : Source F) (G : ByteOracleFn) (dv : SourceValue F) (cb : ByteArray)
    (r : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∃ (u : SourceValue F) (a m : Heap F) (i n : F) (ds readers bs : List (Call F))
    (dl bl : List V6Entry),
    ObsFnV6 s.world G "FixedIxvmKey::assert_vk_digest" [dv] h u a ds dl ∧
    Heap.Extends a m ∧
    RepU64ListList m (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
    ObsFnV6 s.world G "FixedIxvmKey::verify_batch_at_fixed" [.field i, .field n, r]
      m (.field 1) h' bs bl ∧
    FieldArgsBounded bs callBound ∧ bs ⊆ cs ∧ bl <:+: log ∧
    cs = ⟨"FixedIxvmKey::assert_vk_digest", [dv], h⟩ :: (ds ++ readers ++
      ⟨"FixedIxvmKey::verify_batch_at_fixed", [.field i, .field n, r], m⟩ :: bs)

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.verify_child_fixed`. -/
theorem verify_child_fixedG {s : Source F} {G : ByteOracleFn}
    {dv key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (Refine.Aggr.FixedDispatch.closureOf
        Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_verify_child_fixed))
    (shared : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h' (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      BatchObsG s G dv cb r h h' cs log := by
  have extAll := obsFnG_v6_heap_extends ob
  rcases Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed».obsG
      lookup rfl ob with
    ⟨u, a, ds, dl, k1, idx, len, k2, ci, cn, v, b, ss, sl, m, rs, rl, claims, rest,
      z, d, bs, bl, digest, ty, pair, -, -, stream, read, ld, batch, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Generic.Ty.subst, Generic.Ty.toCore, List.map_cons, List.map_nil] at ty
  obtain ⟨i, n, he⟩ := Refine.Outer.hint_pair_fields (w := s) ty
  have eq := he.symm.trans pair
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have stream0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedLeafG shared (by decide +kernel) stream)).1
  have read0 := (obsFnV6_toObsFn_of_leafBody rfl
    (transferFixedLeafG shared (by decide +kernel) read) (readClaims_body _)).1
  obtain ⟨ext₁, l, size, bytes⟩ := Refine.Outer.read_byte_stream_bounded stream0
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨ext₂, ok, _, _, hv, row, tail⟩ :=
    read_claims_refines_lax read0 (show RepBytes b (WireBridge.ofBytes l) v from ⟨l, rfl, bytes⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have stop := nil_of_load tail ld
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨extAll, cb, hsize ▸ size, by rw [heq]; exact ok, by rw [heq]; exact stop,
    by rw [heq]; exact repU64ListList_mono (obsFnG_v6_heap_extends batch) row,
    u, a, m, i, n, ds,
    ⟨"StarkIO::read_byte_stream", [.field 2, ci, cn], a⟩ ::
      (ss ++ ⟨"StarkVerifier::read_claims", [v], b⟩ :: rs), bs, dl, bl,
    digest, ext₁.trans ext₂, by rw [heq]; exact row, batch,
    hb.mono fun x hx => by simp [hx], fun x hx => by simp [hx], by solve_log_infix, ?_⟩
  simp only [List.append_assoc, List.cons_append]

/-- Oracle-parametric twin of `Refine.Aggr.FixedBatch.entry`, exposing the
`FixedIxvmKey::verify_batch_fixed` sub-derivation with sub-log `lv <:+: log`. -/
theorem fixed_batch_entryG {s : Source F} {G : ByteOracleFn}
    {dv r : SourceValue F} {cb : ByteArray} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : Refine.Aggr.FixedBatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (ob : BatchObsG s G dv cb r h h' cs log) :
    ∃ (B : BatchProof) (bv found : SourceValue F) (m t : Heap F)
      (vc sc : List (Call F)) (lv : List V6Entry),
      Refine.ProofDes.BatchProofOk 1 B ∧ Refine.RepBatch m B bv ∧
      ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv ∧
      FieldArgsBounded vc callBound ∧ vc ⊆ cs ∧ lv <:+: log ∧
      ObsFn W "StarkVerifier::assert_same_claims" [found, r] t (.field 1) h' sc ∧
      Heap.Extends h m ∧ Heap.Extends m t ∧
      RepU64ListList t (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      (∀ X, RepU64ListList t X found →
        h' = t ∧ assertSameClaims X (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = 1 ∧
        X = (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val) := by
  obtain ⟨_, _, a, i, n, _, _, bs, _, bl, digest, ext, rows, batch, bound, sub, hli, _⟩ := ob
  rcases Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_at_fixed».obsG
      (Refine.Aggr.FixedBatch.lookups checked).1 rfl batch with
    ⟨m, rc, rl, bv, stop, _, found, t, vc, lv, _, _, sc, sl,
      read, add, pos, ver, same, rfl, _, rfl, calls, hlogB⟩
  have read0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedSourceG shared (by decide +kernel) read)).1
  have same0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedSourceG shared (by decide +kernel) same)).1
  obtain ⟨e, B, _, ok, rep, ret⟩ := Refine.ProofDes.read_batch_shape_rep
    (pin := 1) (i := i) (by unfold Canon; decide) read0.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ret
  obtain ⟨rfl, -⟩ := ret
  have subV : vc ⊆ bs := fun x hx => by rw [calls]; simp [hx]
  have hliV : lv <:+: bl := by rw [hlogB]; solve_log_infix
  have e' := obsFnG_v6_heap_extends ver
  have row := repU64ListList_mono (e.trans e') rows
  refine ⟨B, bv, found, m, t, vc, sc, lv, ok, rep, ver, bound.mono subV,
    fun x hx => sub (subV hx), hliV.trans hli, same0,
    (obsFnG_v6_heap_extends digest).trans (ext.trans e), e', row, ?_⟩
  intro X hx
  obtain ⟨eq, yes, _⟩ := Refine.Mmcs.assert_same_claims_refines same0.erase hx row
  exact ⟨eq, yes, (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp yes⟩

/-- Callback interface for `FixedIxvmKey::verify_batch_fixed` under `ObsFnV6 s.world G` against a
pinned system `S` with `S.params.pinning = 1` (to be discharged by lifting `FixedShard` /
`FixedBatch` in a subsequent step). -/
structure VerifyBatchFixedLeafG (s : Source F) (G : ByteOracleFn) (fuel : Nat) (S : SysKey)
    (P : TracePred) : Prop where
  verify_batch_fixedG : ∀ {B : BatchProof} {bv found : SourceValue F} {m t : Heap F}
      {vc : List (Call F)} {lv : List V6Entry},
    Refine.ProofDes.BatchProofOk 1 B →
    Refine.RepBatch m B bv →
    ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) →
    ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv →
    FieldArgsBounded vc callBound → P vc lv →
    (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
      RepU64ListList t (verifyBatchWithFloorGF G fuel 1 S B).claims found ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ lv)

/-- Oracle-parametric observation of `Aggregation::aggr_verify_child_fixed`, reusing
`FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed»` and
`FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_at_fixed»` and isolating the fixed-key shard
loop behind `VerifyBatchFixedLeafG`. -/
theorem verify_child_fixed_observedGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {dv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (Refine.Aggr.FixedDispatch.closureOf
        Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_verify_child_fixed))
    (leafOk : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (batchOk : Refine.Aggr.FixedBatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hpin1 : (readSystem (WireBridge.ofBytes kb.data.toList)).val.params.pinning = 1)
    (V : VerifyBatchFixedLeafG s G fuel (readSystem (WireBridge.ofBytes kb.data.toList)).val P)
    (hmono : TracePredMono P)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : P cs log)
    (hcl : ∀ {B : BatchProof} {bv found : SourceValue F} {m t : Heap F}
        {vc : List (Call F)} {lv : List V6Entry},
      Refine.RepBatch m B bv →
      ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv →
      RepU64ListList t (batchClaims B.headers) found) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  obtain ⟨ext, cb, hsize, hok, hrest, hrep, hbo⟩ := verify_child_fixedG lookup leafOk ob hb
  refine ⟨ext, cb, hsize, hok, hrest, hrep, ?_⟩
  intro small
  have hsmallL : cb.data.toList.length < 2 ^ 35 := by
    rw [Array.length_toList]
    exact small
  have hclEq := Refine.SysDes.readClaims_of_lax hok hrest hsmallL
  have hct := claimsTotalOk_of_readClaimsLax hok hrest hsmallL
  obtain ⟨B, bv, found, m, t, vc, sc, lv, hBok1, hrepB, hver, hbv, hsubV, hliV, _, _, _, _, hsameOf⟩ :=
    fixed_batch_entryG batchOk shared hbo
  obtain ⟨-, hsame1, -⟩ := hsameOf (batchClaims B.headers) (hcl hrepB hver)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    Refine.StarkVerifier.claimsTotalOk_of_same hsame1 hct
  obtain ⟨hvok, hrfound, hlogV⟩ := V.verify_batch_fixedG hBok1 hrepB hBtotal hver hbv
    (hmono hsubV hliV hsamp)
  obtain ⟨-, hsame2, -⟩ := hsameOf _ hrfound
  rw [← hclEq] at hok hct hsame2 hrep
  have hBok : Refine.ProofDes.BatchProofOk
      (readSystem (WireBridge.ofBytes kb.data.toList)).val.params.pinning B := by
    rw [hpin1]; exact hBok1
  obtain ⟨pb, hrb, hbvCore⟩ :=
    verifyBatchBytesCoreGF_of_accept hsys hok hBok hvok hsame2 hct.toShort
  rw [verifyBatchWithFloorGF_claims_eq hvok] at hsame2
  refine ⟨hok, hrep, B, pb, hBok, hvok, hsame2, hrb, hbvCore, fun hle e he => ?_⟩
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hok hrb] at he
  exact hliV.subset (hlogV hle e he)

/-! ## Section 9: Axiom Audits -/

/-- info: 'RefineG.AggrSlice.verify_child_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_observedGF

/-- info: 'RefineG.AggrSlice.ix_aggr_goodG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_goodG

/-- info: 'RefineG.AggrSlice.ix_aggr_children_acceptedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_acceptedG

/-- info: 'RefineG.AggrSlice.ix_aggr_children_weakAcceptedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_weakAcceptedG

/-- info: 'RefineG.AggrSlice.verify_child_fixed_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_fixed_observedGF

end RefineG.AggrSlice

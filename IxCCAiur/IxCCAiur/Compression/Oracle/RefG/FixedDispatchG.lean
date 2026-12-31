import IxCCAiur.Compression.Oracle.RefG.AggrSliceG
import IxCCAiur.Compression.Oracle.RefG.StarkVerifierG
import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.Wb.MirrorStrictG
import IxCCAiur.Compression.Refine.Aggr.FixedEntry
import IxCCAiur.Compression.Refine.Aggr.FixedParent

/-! # Oracle-Parametric Fixed-Key Controller Dispatch, Batch, Entry, and Parent (`RefineG.FixedDispatch`)

Lifts the fixed-key IxVM-C aggregator dispatch, batch, shard-loop, entry, and parent refinement
modules (`Refine.Aggr.{FixedShardLoop, FixedBatch, FixedDispatch, FixedEntry, FixedParent}`) from
`ObsFn s.world` against concrete `keyedDigest` to `Oracle.ObsFnGBridge.ObsFnV6 s.world G` against
an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs
explicitly throughout.

## Structure

1. **Log-infix tactic, static `v6IsOracle`-freeness drop, and `assert_vk_digest`:**
   - Transfers shared `MultiStarkSource.Aggregate.source` helpers via
     `RefineG.AggrSlice.obsFnG_of_sharedCalls` and drops every helper outside the 43
     `v6IsOracle`-reaching templates of `MultiStarkSource.Aggregate.program` to `ObsFn W`.
   - Drops the four pure fixed-key batch-policy helpers (`fixedPolicyFns`) to `ObsFn s.world` via
     `Oracle.ObsFnGBridge.obsFnG_toObsFn_of_staticFree_batch`.
   - Proves `fixedKeyDigest_eq_of_obsG` directly from `Refine.Aggr.FixedKeyDigest.check` without
     any extra static-freeness hypothesis.
2. **Callee interface (`FixedCalleesG`):**
   - Bundles the three oracle-reaching callees:
     `FixedIxvmKey::verify_shard_fixed`, `FixedIxvmKey::batch_challenges_fixed`, and
     `RefineG.AggrSlice.VerifyBatchAtLeafG G fuel P` (for recursive children).
3. **Fixed-key shard loop (`FixedShardLoop` lift):**
   - `verify_shards_fixed_refinesGF` and its strict `fuel = 64` specialization
     `verify_shards_fixed_refinesG`, proving `(verifyShardsWithFloorGWithLog G 1 ...).2 ⊆ log`
     when `fuel ≤ 64`.
4. **Fixed-key batch controller (`FixedBatch` lift):**
   - `verify_batch_fixed_claimsG` (discharging the `hcl` premise of
     `RefineG.AggrSlice.verify_child_fixed_observedGF`).
   - `StepsG`, `fixed_batch_bodyG`, `CalculationsGF`, `CalculationsG`, and
     `fixed_batch_calculationsGF` (bypassing the generic mirror, targeting
     `WireBridgeG.FixedChild.RunG` / `Oracle.CallsLog.runGTrace`).
   - `fixedKeyMirrorCompat` (a pure static-key `Bool` check relating `FlatIxvmTables` row weights
     and ROM widths to `SysKey.circuits`), `verify_batch_fixed_refinesGF`, and
     `verifyBatchFixedLeafG` (discharging `RefineG.AggrSlice.VerifyBatchFixedLeafG`).
   - `verify_child_fixed_observedGF_of_callees` (plugging `verifyBatchFixedLeafG` and
     `verify_batch_fixed_claimsG` into `RefineG.AggrSlice.verify_child_fixed_observedGF`).
5. **Dispatch and parent (`FixedDispatch` / `FixedParent` lift):**
   - `ChildResultG`, `ChildG`, `dispatch_leaf_obsG`, `dispatch_recursive_resultG`,
     `dispatch_recursiveG`, `dispatch_leafG`, and `fixed_parent_observedGF`.
   - `dispatch_leafG` and `fixed_parent_observedGF` operate directly on `WireBridgeG.FixedChild.RunG`,
     `WireBridgeG.FixedChild.acceptsG`, `WireBridgeG.fixedChild_pinnedWeak_of_acceptsG`, and
     `Oracle.CallsLog.runGTrace`, without requiring `fixedKeyMirrorCompat`.
6. **Fixed-key aggregator entry (`FixedEntry` lift):**
   - `fixed_entry_observedGF` covering all 19 aggregation shapes of `MultiStark::ix_aggr` with
     sub-call and sub-log infix tracking.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace RefineG.FixedDispatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure CompressWrapPureG AggregatePure RecursionEntryPure
open WireBridge WireBridge.FixedChild
open Oracle.ObsFnGBridge
open CallsLogBase
open Refine.LenientG
open Refine (Canon natV natCast_inj p FieldArgsBounded callBound
  RepBytes RepU64List RepU64ListList repU64ListList_mono)
open Refine.Aggr
open Refine.Aggr.B2M16 (Addr64 RepAddr64 AllowedParams64 allowedV64 allowedA64 b2m16Addr
  b2m16KeyDigest addr64V addr64Word addr64Word_eq addr64Word_lt addr64Words16
  addr64_eq_of_words16 projectValue_addr64V)
open Refine.StarkVerifier (SysOk OodKeyOk ClaimsTotalOk ClaimsShort readSystem_extra_ok
  pinsInputOk_of_pinsOk validBytes_encodeBatchProof
  batchClaims_toL circuitsL_toL extssL_toL closurePairsBoundsLeaf_closed
  fixedRowWeightsWithRom_of_cover)
open Refine.ProofDes (headersL proofsL messagesL roundL extsL countBound)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp batchClaimsFp_eq)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)
open WireBridgeG.MirrorStrict (verifyRootBytesStrictDerivedWeakG
  verifyRootBytesStrictDerivedQG restDerivedBQG verifyBatchBytesPinnedWeakOf_of_strictDerivedG
  fixedChild_pinnedWeak_of_acceptsG)
open RefineG.AggrSlice (TracePred TracePredMono VerifyBatchAtLeafG VerifyBatchFixedLeafG
  ChildObservedGF BatchObsG obsFnG_of_sharedCalls
  verify_child_observedGF verify_child_fixedG fixed_batch_entryG verify_child_fixed_observedGF)

open private Refine.StarkVerifier.ofBytes_byteListToUInt8List
  Refine.StarkVerifier.shardRowsCheck_bounds
  from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

open private Refine.Aggr.FixedKeyDigest.packLe4Code Refine.Aggr.FixedKeyDigest.assertion
  Refine.Aggr.FixedKeyDigest.code Refine.Aggr.FixedKeyDigest.word
  from IxCCAiur.Compression.Refine.Aggr.FixedKeyDigest

open private Refine.Aggr.FixedShardLoop.roots
  from IxCCAiur.Compression.Refine.Aggr.FixedShardLoop

open private Refine.Aggr.FixedEntry.helpers
  from IxCCAiur.Compression.Refine.Aggr.FixedEntry

open private Refine.Aggr.FixedLoader.digest_proj
  from IxCCAiur.Compression.Refine.Aggr.FixedLoader

open private Refine.Aggr.FixedRecursive.recursive_claim
  from IxCCAiur.Compression.Refine.Aggr.FixedRecursive

open private Refine.EndToEnd.CompiledIxVMOuterAggrExtract.fieldWords_rel
  Refine.EndToEnd.CompiledIxVMOuterAggrExtract.claimDigest
  Refine.EndToEnd.CompiledIxVMOuterAggrExtract.claimDigest_spec
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

open private RefineG.AggrSlice.shardBoundsLeafGF_closed
  RefineG.AggrSlice.verifyShardsGF_accept
  RefineG.AggrSlice.forall₂_left'
  RefineG.AggrSlice.forall₂_right'
  RefineG.AggrSlice.length_le_flatMap'
  RefineG.AggrSlice.pinsOk_bit'
  RefineG.AggrSlice.pinsOk_accept'
  RefineG.AggrSlice.shardPinsOk_accept'
  RefineG.AggrSlice.extGlListLen_eq'
  RefineG.AggrSlice.roundL_toL
  RefineG.AggrSlice.extsL_toL
  RefineG.AggrSlice.shardHeaderListLen_eq'
  from IxCCAiur.Compression.Oracle.RefG.AggrSliceG

open Refine.StarkVerifier (ofBytes_byteListToUInt8List shardRowsCheck_bounds)
open Refine.Aggr.FixedLoader (digest_proj)
open Refine.Aggr.FixedRecursive (recursive_claim)
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract (fieldWords_rel claimDigest claimDigest_spec)
open RefineG.AggrSlice (shardBoundsLeafGF_closed verifyShardsGF_accept
  forall₂_left' forall₂_right' length_le_flatMap' pinsOk_bit' pinsOk_accept'
  shardPinsOk_accept' extGlListLen_eq' roundL_toL extsL_toL shardHeaderListLen_eq')

/-! ## Section 1: Log-Infix Tactic, Static Oracle-Freeness Drop, and Key-Digest Inversion -/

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

open private RefineG.StarkVerifier.drop_sym RefineG.StarkVerifier.isSafeSym
  from IxCCAiur.Compression.Oracle.RefG.StarkVerifierG

private theorem dropW {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : RefineG.StarkVerifier.isSafeSym name = true) :
    ObsFn W name args h r h' cs :=
  RefineG.StarkVerifier.drop_sym ob hsafe

private def allSafeSyms : List String :=
  [ "Pcs::eg3_add",
    MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::ShardHeader>»,
    MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::Proof>»,
    MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>»,
    "StarkVerifier::assert_shard_count_ok",
    "StarkVerifier::assert_closure_pairs",
    "StarkVerifier::batch_claims",
    "StarkVerifier::messages_acc",
    "StarkVerifier::ext_is_zero",
    "Aggregation::aggr_load_sys",
    "Aggregation::aggr_only_claim",
    "Aggregation::aggr_claim_field",
    "Aggregation::aggr_claim_digest",
    "Aggregation::aggr_assert_digest",
    "StarkIO::read_byte_stream",
    "B2M16::hash",
    "B2M16::pack_digest",
    "Aggregation::aggr_read_address",
    "ProofDeserialize::read_u64",
    "UInt64::to_field",
    "UInt8::to_field" ]

private theorem allSafeSyms_ok :
    allSafeSyms.all RefineG.StarkVerifier.isSafeSym = true := by
  decide +kernel

private theorem drop_sharedG {s : Source F} {G : ByteOracleFn} {roots extra : List String}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : sharedCalls s MultiStarkSource.Aggregate.source (roots ++ extra) = true)
    (mem : name ∈ roots) (hsafe : name ∈ allSafeSyms)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFn W name args h r h' cs :=
  dropW (obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob)
    (List.all_eq_true.mp allSafeSyms_ok name hsafe)

/-- The four pure fixed-key batch-policy helpers called by `FixedIxvmKey::verify_batch_fixed`. -/
def fixedPolicyFns : List String :=
  [ "FixedIxvmKey::assert_batch_bounds_fixed",
    "FixedIxvmKey::assert_row_budget_fixed",
    "FixedIxvmKey::assert_closure_widths_ok_fixed",
    "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed" ]

private theorem drop_policyG {s : Source F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hfree : fnsFreeOfV6 s fixedPolicyFns = true) (hmem : name ∈ fixedPolicyFns)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFn s.world name args h r h' cs :=
  (obsFnG_toObsFn_of_staticFree_batch hfree hmem ob).1

private theorem toField_idG {s : Source F} {G : ByteOracleFn}
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    {x y : SourceValue F} {m m' : Heap F} {cs : List (Call F)} {lg : List V6Entry}
    (ev : ObsFnV6 s.world G "UInt8::to_field" [x] m y m' cs lg) :
    y = x ∧ m' = m := by
  have obW := dropW (obsFnG_of_sharedCalls htf (by simp) ev) (by decide +kernel)
  obtain ⟨rfl, rfl, -⟩ := MultiStarkSource.Aggregate.Obs.«UInt8::to_field».obs obW
  exact ⟨rfl, rfl⟩

private theorem packLe4_specG {s : Source F} {G : ByteOracleFn}
    (hp : FixedDispatch.matchesFunction s "FixedIxvmKey::pack_le4"
      Refine.Aggr.FixedKeyDigest.packLe4Code = true)
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    {b0 b1 b2 b3 : UInt8} {y : SourceValue F} {m m' : Heap F}
    {cs : List (Call F)} {lg : List V6Entry}
    (ev : ObsFnV6 s.world G "FixedIxvmKey::pack_le4"
      [IxVM.Refinement.Ingress.bv b0, IxVM.Refinement.Ingress.bv b1,
       IxVM.Refinement.Ingress.bv b2, IxVM.Refinement.Ingress.bv b3] m y m' cs lg) :
    y = natV (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) ∧ m' = m := by
  have d := ObsFnG.function_inv (s := s) (FixedDispatch.lookup_of_match hp)
    (by simp [FixedDispatch.closureOf, Refine.Aggr.FixedKeyDigest.packLe4Code,
      ControlLower.hasControl]) (by decide) ev
  simp only [FixedDispatch.closureOf, Refine.Aggr.FixedKeyDigest.packLe4Code,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left] at d
  have evalVarToField : ∀ {nm : String} {u : UInt8} {z : SourceValue F} {m0 m1 : Heap F}
      {c0 : List (Call F)} {l0 : List V6Entry},
      ([("b0", IxVM.Refinement.Ingress.bv b0), ("b1", IxVM.Refinement.Ingress.bv b1),
        ("b2", IxVM.Refinement.Ingress.bv b2), ("b3", IxVM.Refinement.Ingress.bv b3)] :
          Environment F Nat).find? (·.1 == nm) = some (nm, IxVM.Refinement.Ingress.bv u) →
      ObsExprG s.world v6IsOracle (V6OracleRel G) []
        [("b0", IxVM.Refinement.Ingress.bv b0), ("b1", IxVM.Refinement.Ingress.bv b1),
         ("b2", IxVM.Refinement.Ingress.bv b2), ("b3", IxVM.Refinement.Ingress.bv b3)]
        (.call "UInt8::to_field" (some []) [.var nm]) m0 z m1 c0 l0 →
      z = .field (u.toNat : F) ∧ m1 = m0 := by
    intro nm u z m0 m1 c0 l0 hlook dc
    obtain ⟨vs, mh, _, _, _, _, args, call, _, _⟩ := dc.call_inv
    rw [instanceName_plain_some] at call
    obtain ⟨u0, us0, m0', _, _, _, _, rfl, dv, anil, _, _⟩ := args.cons_inv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := anil.nil_inv
    obtain ⟨hl, rfl, rfl, rfl⟩ := dv.var_inv
    have hvu := (Prod.mk.inj (Option.some.inj (hl.symm.trans hlook))).2
    subst hvu
    exact toField_idG htf call
  obtain ⟨lhs3, rhs3, m3, _, _, _, _, d2, d3, op3, _, _⟩ := d.binary_inv
  obtain ⟨lhs2, rhs2, m2, _, _, _, _, d1, d2r, op2, _, _⟩ := d2.binary_inv
  obtain ⟨lhs1, rhs1, m1, _, _, _, _, d0, d1r, op1, _, _⟩ := d1.binary_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b0) rfl d0
  obtain ⟨c1l, c1r, m1', _, _, _, _, dl1, dr1, om1, _, _⟩ := d1r.binary_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dl1.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b1) rfl dr1
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om1
  obtain rfl := IxVM.Refinement.Ingress.binop_add op1
  obtain ⟨c2l, c2r, m2', _, _, _, _, dl2, dr2, om2, _, _⟩ := d2r.binary_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dl2.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b2) rfl dr2
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om2
  obtain rfl := IxVM.Refinement.Ingress.binop_add op2
  obtain ⟨c3l, c3r, m3', _, _, _, _, dl3, dr3, om3, _, _⟩ := d3.binary_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dl3.literal_inv
  obtain ⟨rfl, rfl⟩ := evalVarToField (u := b3) rfl dr3
  obtain rfl := IxVM.Refinement.Ingress.binop_mul om3
  obtain rfl := IxVM.Refinement.Ingress.binop_add op3
  refine ⟨?_, rfl⟩
  simp only [natV, Value.field.injEq]
  push_cast
  ring

private theorem keyDigest_stepG {s : Source F} {G : ByteOracleFn} {a : Addr64} {k n : Nat}
    (hk : k < 16) {name msg : String} {rest : Aiur.Generic.Expr F} {v r : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)} {log : List V6Entry}
    (hp : FixedDispatch.matchesFunction s "FixedIxvmKey::pack_le4"
      Refine.Aggr.FixedKeyDigest.packLe4Code = true)
    (htf : sharedCalls s MultiStarkSource.Aggregate.source ["UInt8::to_field"] = true)
    (ok : Refine.Aggr.FixedKeyDigest.word s name n = true)
    (ev : ObsExprG s.world v6IsOracle (V6OracleRel G) [] [("a", addr64V a), ("actual", v)]
      (Refine.Aggr.FixedKeyDigest.assertion k name msg rest) h r h' calls log) :
    addr64Word a k = n ∧
      ∃ calls' log', ObsExprG s.world v6IsOracle (V6OracleRel G) []
        [("a", addr64V a), ("actual", v)] rest h r h' calls' log' := by
  obtain ⟨bound, lit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, _, _, eq, pat, tail, _, _⟩ := ev.letValue_inv
  obtain ⟨_, args, app⟩ := eq.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, callExpr, restArgs, _, _⟩ := args.cons_inv
  obtain ⟨vs, mh, _, _, _, _, cargs, call, _, _⟩ := callExpr.call_inv
  rw [instanceName_plain_some] at call
  have evalIdx : ∀ {i : Nat} (hi : i < 64) {z : SourceValue F} {m0 m1 : Heap F}
      {c0 : List (Call F)} {l0 : List V6Entry},
      ObsExprG s.world v6IsOracle (V6OracleRel G) [] [("a", addr64V a), ("actual", v)]
        (.index (.var "a") i) m0 z m1 c0 l0 →
      z = IxVM.Refinement.Ingress.bv a[i] ∧ m1 = m0 := by
    intro i hi z m0 m1 c0 l0 di
    obtain ⟨va, dv, pr⟩ := di.index_inv
    obtain ⟨hl, rfl, rfl, rfl⟩ := dv.var_inv
    cases hl
    rw [projectValue_addr64V a i hi] at pr
    exact ⟨(Except.ok.inj pr).symm, rfl⟩
  obtain ⟨u0, us0, m0, _, _, _, _, rfl, di0, a1, _, _⟩ := cargs.cons_inv
  obtain ⟨u1, us1, m1, _, _, _, _, rfl, di1, a2, _, _⟩ := a1.cons_inv
  obtain ⟨u2, us2, m2, _, _, _, _, rfl, di2, a3, _, _⟩ := a2.cons_inv
  obtain ⟨u3, us3, m3, _, _, _, _, rfl, di3, a4, _, _⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di0
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di1
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di2
  obtain ⟨rfl, rfl⟩ := evalIdx (by omega) di3
  obtain ⟨rfl, rfl⟩ := packLe4_specG hp htf call
  obtain ⟨_, _, _, _, _, _, _, rfl, constObs, last, _, _⟩ := restArgs.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := constObs.global_literal_inv (eq_of_isLiteral lit)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := last.nil_inv
  obtain ⟨heq, rfl⟩ := Builtin.assertEq_inv app
  obtain rfl := matchPattern_wildcard_inv pat
  have hwd : addr64Word a k =
      (a[4 * k]'(by omega)).toNat + 256 * (a[4 * k + 1]'(by omega)).toNat +
      65536 * (a[4 * k + 2]'(by omega)).toNat + 16777216 * (a[4 * k + 3]'(by omega)).toNat := by
    rw [addr64Word_eq a ⟨k, hk⟩]; simp [addr64Words16]
  rw [← hwd] at heq
  simp only [List.nil_append] at tail
  exact ⟨natCast_inj (lt_p_of_lt32 (addr64Word_lt a k))
    (lt_p_of_lt32 (of_decide_eq_true bound)) (Value.field.inj heq), _, _, tail⟩

/-- Oracle-parametric twin of `Refine.Aggr.FixedKeyDigest.eq_of_obs`. An accepting invocation of
`FixedIxvmKey::assert_vk_digest` on a represented 64-byte `B2M16` address forces full 64-byte
equality with `expected`. -/
theorem fixedKeyDigest_eq_of_obsG {s : Source F} {G : ByteOracleFn}
    {a expected : Addr64} {v r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (ok : FixedKeyDigest.check s expected = true) (ha : RepAddr64 h a v)
    (ev : ObsFnV6 s.world G "FixedIxvmKey::assert_vk_digest" [v] h r h' calls log) :
    a = expected := by
  simp only [FixedKeyDigest.check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨hfn, hp, htf, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := ok
  have d0 := ObsFnG.function_inv (s := s) (FixedDispatch.lookup_of_match hfn)
    (by simp [FixedDispatch.closureOf, Refine.Aggr.FixedKeyDigest.code,
      Refine.Aggr.FixedKeyDigest.assertion, ControlLower.hasControl]) (by decide) ev
  simp only [FixedDispatch.closureOf, Refine.Aggr.FixedKeyDigest.code, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_left] at d0
  obtain ⟨va, m0, bs0, _, _, _, _, dload, mt0, a0, _, _⟩ := d0.letValue_inv
  obtain ⟨pv, dvar, hld⟩ := dload.load_inv
  obtain ⟨hl, rfl, rfl, rfl⟩ := dvar.var_inv
  cases hl
  rw [ha.load] at hld
  cases hld
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨e0,  _, _, a1⟩  := keyDigest_stepG (by omega) hp htf w0  a0
  obtain ⟨e1,  _, _, a2⟩  := keyDigest_stepG (by omega) hp htf w1  a1
  obtain ⟨e2,  _, _, a3⟩  := keyDigest_stepG (by omega) hp htf w2  a2
  obtain ⟨e3,  _, _, a4⟩  := keyDigest_stepG (by omega) hp htf w3  a3
  obtain ⟨e4,  _, _, a5⟩  := keyDigest_stepG (by omega) hp htf w4  a4
  obtain ⟨e5,  _, _, a6⟩  := keyDigest_stepG (by omega) hp htf w5  a5
  obtain ⟨e6,  _, _, a7⟩  := keyDigest_stepG (by omega) hp htf w6  a6
  obtain ⟨e7,  _, _, a8⟩  := keyDigest_stepG (by omega) hp htf w7  a7
  obtain ⟨e8,  _, _, a9⟩  := keyDigest_stepG (by omega) hp htf w8  a8
  obtain ⟨e9,  _, _, a10⟩ := keyDigest_stepG (by omega) hp htf w9  a9
  obtain ⟨e10, _, _, a11⟩ := keyDigest_stepG (by omega) hp htf w10 a10
  obtain ⟨e11, _, _, a12⟩ := keyDigest_stepG (by omega) hp htf w11 a11
  obtain ⟨e12, _, _, a13⟩ := keyDigest_stepG (by omega) hp htf w12 a12
  obtain ⟨e13, _, _, a14⟩ := keyDigest_stepG (by omega) hp htf w13 a13
  obtain ⟨e14, _, _, a15⟩ := keyDigest_stepG (by omega) hp htf w14 a14
  obtain ⟨e15, _, _, _⟩   := keyDigest_stepG (by omega) hp htf w15 a15
  apply addr64_eq_of_words16
  intro k
  fin_cases k <;> assumption

/-! ## Section 2: Fixed-Key Oracle-Reaching Callee Interface (`FixedCalleesG`) -/

/-- Callee interface for the fixed-key aggregator controller under `ObsFnV6 s.world G` at sampler
fuel `fuel`, pinned system `S`, and trace predicate `P`:
- `verify_shard_fixedG`: oracle-parametric twin of `Refine.Aggr.FixedShard.result` with
  `CallsLogBase.verifyShardWithFloorGWithLog` inclusion when `fuel ≤ 64`.
- `batch_challenges_fixedG`: oracle-parametric twin of `Refine.Aggr.FixedChallenge.transcript` with
  `pinsOk = 1` and `CallsLogBase.batchChallengesGWithLog` inclusion when `fuel ≤ 64`.
- `verify_batch_atG`: `RefineG.AggrSlice.VerifyBatchAtLeafG G fuel P` for recursive children. -/
structure FixedCalleesG (s : Source F) (G : ByteOracleFn) (fuel : Nat) (S : SysKey)
    (P : TracePred) : Prop where
  verify_shard_fixedG :
    ∀ {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
      {lch fch z0 : ExtGl} {pins : ExtGlListList}
      {hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      Refine.RepShardHeader h hd hv → Refine.ProofDes.ShardHeaderWf countBound hd →
      shard < 2 ^ 32 →
      Refine.RepProof h q qv → Refine.ProofDes.ShardProofWf countBound q →
      RepBytes h inp iv → byteListLen inp < 2 ^ 58 →
      Refine.RepExt h lch lv → Refine.RepExt h fch fv → Refine.RepExt h z0 zv →
      Refine.RepExtListList h pins nv → Refine.ProofDes.ExtListListWf countBound pins →
      (pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) →
      ObsFnV6 s.world G "FixedIxvmKey::verify_shard_fixed"
        [hv, natV shard, qv, iv, zv, lv, fv, nv] h r h' cs log →
      FieldArgsBounded cs callBound → P cs log →
      (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
        Refine.RepExt h'
          (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r ∧
        (fuel ≤ 64 →
          ∀ e ∈ (verifyShardWithFloorGWithLog G 1 S hd shard q inp lch fch z0 pins).2, e ∈ log)
  batch_challenges_fixedG :
    ∀ {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
      {hv mv nv zv lv fv iv : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      (headersL H).length ≤ 65536 →
      Refine.ProofDes.ShardHeaderListWf countBound H →
      (∀ hd ∈ headersL H, Refine.StarkVerifier.HeaderOk hd) →
      Refine.StarkVerifier.MessagesOk M →
      Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M →
      Refine.ProofDes.OpenedRoundWf countBound N →
      Refine.RepShardHeaderList h H hv → Refine.RepBatchMessageList h M mv →
      Refine.RepOpenedRound h N nv →
      ObsFnV6 s.world G "FixedIxvmKey::batch_challenges_fixed"
        [hv, mv, nv] h (.tuple [zv, lv, fv, iv]) h' cs log →
      FieldArgsBounded cs callBound → P cs log →
      (batchChallengesGF G fuel S H M N).ok = 1 ∧
        byteListLen (batchChallengesGF G fuel S H M N).input = 56 ∧
        pinsOk S.circuits S.prepIndices H N = 1 ∧
        Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).z0 zv ∧
        Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).lch lv ∧
        Refine.StarkVerifier.RepExt h' (batchChallengesGF G fuel S H M N).fch fv ∧
        RepBytes h' (batchChallengesGF G fuel S H M N).input iv ∧
        (fuel ≤ 64 → ∀ e ∈ (batchChallengesGWithLog G S H M N).2, e ∈ log)
  verify_batch_atG : VerifyBatchAtLeafG G fuel P

/-! ## Section 3: Fixed-Key Shard Loop (`FixedShardLoop` Lift) -/

/-- Oracle-parametric lenient refinement of `FixedIxvmKey::verify_shards_fixed` against
`Refine.LenientG.verifyShardsWithFloorGF G fuel 1`, with `CallsLogBase.verifyShardsWithFloorGWithLog`
inclusion when `fuel ≤ 64`. -/
theorem verify_shards_fixed_refinesGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {S : SysKey} {P : TracePred}
    (hs : FixedShardLoop.check s = true)
    (callees : FixedCalleesG s G fuel S P) (hmono : TracePredMono P)
    {H : ShardHeaderList} {Prf : ShardProofList} {N : OpenedRound} {i : Nat}
    {inp : ByteList} {z0 lch fch acc : ExtGl}
    {h t : Heap F} {hv pv nv iv zv lv fv av out : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (cap : i + (headersL H).length ≤ 65536)
    (hh : Refine.RepShardHeaderList h H hv)
    (wh : ∀ hd ∈ headersL H, Refine.ProofDes.ShardHeaderWf countBound hd)
    (hp : Refine.RepProofList h Prf pv)
    (wp : ∀ q ∈ proofsL Prf, Refine.ProofDes.ShardProofWf countBound q)
    (hn : Refine.StarkVerifier.RepRound h N nv)
    (wn : ∀ pins ∈ roundL N, Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : ∀ pins ∈ roundL N,
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hz : Refine.StarkVerifier.RepExt h z0 zv)
    (hl : Refine.StarkVerifier.RepExt h lch lv)
    (hf : Refine.StarkVerifier.RepExt h fch fv)
    (ha : Refine.StarkVerifier.RepExt h acc av)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, natV i, iv, zv, lv, fv, av] h out t calls log)
    (hb : FieldArgsBounded calls callBound) (hsamp : P calls log) :
    Heap.Extends h t ∧
      (verifyShardsWithFloorGF G fuel 1 S H Prf N i inp lch fch z0 acc).ok = 1 ∧
      Refine.StarkVerifier.RepExt t
        (verifyShardsWithFloorGF G fuel 1 S H Prf N i inp lch fch z0 acc).lastAcc out ∧
      (fuel ≤ 64 →
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H Prf N i inp lch fch z0 acc).2, e ∈ log) := by
  obtain ⟨lookup, shared⟩ := Bool.and_eq_true_iff.mp hs
  induction H generalizing Prf N i acc h hv pv nv av calls log
  all_goals
    rcases Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_shards_fixed».obsG
        (FixedDispatch.lookup_of_match lookup) rfl ob with
      ⟨ldH, ldP, ldN, hr, ht, -, hlog⟩ |
      ⟨xh, xhr, xp, xpr, xs, xsr, vr, m1, vs, lvs, recs, lrec, nxt, sum, m2, adds, ladd,
        ldH, ldP, ldN, eVS, plus, eAdd, eRec, eq, hlog⟩
  · rw [← Refine.proofNodeEnum_eq] at ldP
    have eP : Prf = .nil :=
      Refine.StarkVerifier.proofs_eq_nil (by rw [Refine.StarkVerifier.proofsL_toL]; exact Refine.StarkVerifier.repList_nil hp ldP)
    rw [← Refine.StarkVerifier.roundNodeEnum_eq] at ldN
    have eN := Refine.StarkVerifier.round_eq_nil (Refine.StarkVerifier.repList_nil hn ldN)
    subst eP eN hr ht
    refine ⟨obsFnG_v6_heap_extends ob, by simp [verifyShardsWithFloorGF],
      by simpa [verifyShardsWithFloorGF] using ha, fun _ e he => ?_⟩
    simp [verifyShardsWithFloorGWithLog, logPure] at he
  · rw [← Refine.headerNodeEnum_eq] at ldH
    obtain ⟨_, _, e, -⟩ := Refine.StarkVerifier.repList_cons hh ldH
    cases e
  · rw [← Refine.headerNodeEnum_eq] at ldH
    cases Refine.StarkVerifier.repList_nil hh ldH
  · rename_i hd rest ih
    rw [← Refine.headerNodeEnum_eq] at ldH
    rw [← Refine.proofNodeEnum_eq] at ldP
    rw [← Refine.StarkVerifier.roundNodeEnum_eq] at ldN
    obtain ⟨_, _, eH, hhd, hrest⟩ := Refine.StarkVerifier.repList_cons hh ldH
    cases eH
    obtain ⟨q, qs, eP, hq, hqs⟩ := Refine.StarkVerifier.repList_cons hp ldP
    obtain ⟨Pr, rfl, ePr⟩ := Refine.StarkVerifier.proofs_toL_cons eP
    obtain ⟨pins, tail, eN, hsp, htail⟩ := Refine.StarkVerifier.repList_cons hn ldN
    obtain ⟨Nr, rfl, eNr⟩ := Refine.StarkVerifier.round_eq_cons eN
    simp only [headersL, List.length_cons] at cap
    have hsubVS : vs ⊆ calls := fun c hc => by rw [eq]; simp [hc]
    have hinfVS : lvs <:+: log := by rw [hlog]; solve_log_infix
    have hsubRec : recs ⊆ calls := fun c hc => by rw [eq]; simp [hc]
    have hinfRec : lrec <:+: log := by rw [hlog]; solve_log_infix
    have hpinsMem : pins ∈ roundL (.cons pins Nr) := by simp [roundL]
    obtain ⟨ok, last, hLogVS⟩ := callees.verify_shard_fixedG hhd (wh hd (by simp [headersL]))
      (by omega) hq (wp q (by simp [proofsL])) hi hInpLen
      (Refine.StarkVerifier.repExt_iff_rep.1 hl) (Refine.StarkVerifier.repExt_iff_rep.1 hf)
      (Refine.StarkVerifier.repExt_iff_rep.1 hz)
      (Refine.StarkVerifier.repExtListList_iff_rep.1 hsp) (wn pins hpinsMem)
      (hPinsSmall pins hpinsMem) eVS (hb.mono hsubVS) (hmono hsubVS hinfVS hsamp)
    have eidx := Refine.StarkVerifier.natV_add_one plus
    subst eidx
    have extVS := obsFnG_v6_heap_extends eVS
    obtain ⟨x, hsum⟩ := Refine.StarkVerifier.eg3Add_leaf
      (Refine.StarkVerifier.repExt_mono extVS ha) (Refine.StarkVerifier.repExt_iff_rep.2 last)
      (drop_sharedG shared (by decide) (by decide) eAdd)
    have ext := extVS.trans x
    have rp : Refine.RepProofList m2 Pr xpr := by
      show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
      rw [ePr]
      exact Aiur.Library.List.repList_heapMono₂ _ Refine.repProof_mono ext hqs
    have rn : Refine.StarkVerifier.RepRound m2 Nr xsr := by
      apply Refine.StarkVerifier.repRound_mono ext
      show Aiur.Library.List.RepList Refine.StarkVerifier.roundNodeEnum
        Refine.StarkVerifier.RepExtListList _ (roundL Nr) _
      rw [eNr]
      exact htail
    obtain ⟨_, tailOk, tailRep, hLogRec⟩ := ih (i := i + 1) (by omega)
      (Aiur.Library.List.repList_heapMono₂ _ Refine.repShardHeader_mono ext hrest)
      (fun hd' hm => wh hd' (by simp [headersL, hm])) rp
      (fun q' hm => wp q' (by simp [proofsL, hm])) rn
      (fun x' hm => wn x' (by simp [roundL, hm]))
      (fun x' hm => hPinsSmall x' (by simp [roundL, hm]))
      (RepBytes.mono ext hi) (Refine.StarkVerifier.repExt_mono ext hz)
      (Refine.StarkVerifier.repExt_mono ext hl) (Refine.StarkVerifier.repExt_mono ext hf)
      hsum eRec (hb.mono hsubRec) (hmono hsubRec hinfRec hsamp)
    refine ⟨obsFnG_v6_heap_extends ob, by simpa [verifyShardsWithFloorGF, nextPins, restPins, ok] using tailOk,
      by simpa [verifyShardsWithFloorGF, nextPins, restPins, ok] using tailRep, ?_⟩
    intro hle e he
    have hShFst : (verifyShardWithFloorGWithLog G 1 S hd i q inp lch fch z0 pins).1 =
        verifyShardWithFloorGF G fuel 1 S hd i q inp lch fch z0 pins :=
      ((verifyShardWithFloorGWithLog_tracks 1 S hd i q inp lch fch z0 pins).val_eq G).trans
        (verifyShardWithFloorGF_eq_pureG_of_le hle (by omega))
    unfold verifyShardsWithFloorGWithLog at he
    simp only [nextPins, restPins, mem_logBind_snd, hShFst, ok, beq_iff_eq, Nat.one_ne_zero,
      ↓reduceIte] at he
    rcases he with he | he
    · exact hinfVS.subset (hLogVS hle e he)
    · exact hinfRec.subset (hLogRec hle e he)

/-- Strict `fuel = 64` specialization of `verify_shards_fixed_refinesGF` targeting
`CompressWrapPureG.verifyShardsWithFloorG G 1`. -/
theorem verify_shards_fixed_refinesG {s : Source F} {G : ByteOracleFn}
    {S : SysKey} {P : TracePred}
    (hs : FixedShardLoop.check s = true)
    (callees : FixedCalleesG s G 64 S P) (hmono : TracePredMono P)
    {H : ShardHeaderList} {Prf : ShardProofList} {N : OpenedRound} {i : Nat}
    {inp : ByteList} {z0 lch fch acc : ExtGl}
    {h t : Heap F} {hv pv nv iv zv lv fv av out : SourceValue F}
    {calls : List (Call F)} {log : List V6Entry}
    (cap : i + (headersL H).length ≤ 65536)
    (hh : Refine.RepShardHeaderList h H hv)
    (wh : ∀ hd ∈ headersL H, Refine.ProofDes.ShardHeaderWf countBound hd)
    (hp : Refine.RepProofList h Prf pv)
    (wp : ∀ q ∈ proofsL Prf, Refine.ProofDes.ShardProofWf countBound q)
    (hn : Refine.StarkVerifier.RepRound h N nv)
    (wn : ∀ pins ∈ roundL N, Refine.ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : ∀ pins ∈ roundL N,
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hz : Refine.StarkVerifier.RepExt h z0 zv)
    (hl : Refine.StarkVerifier.RepExt h lch lv)
    (hf : Refine.StarkVerifier.RepExt h fch fv)
    (ha : Refine.StarkVerifier.RepExt h acc av)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, natV i, iv, zv, lv, fv, av] h out t calls log)
    (hb : FieldArgsBounded calls callBound) (hsamp : P calls log) :
    Heap.Extends h t ∧
      (verifyShardsWithFloorG G 1 S H Prf N i inp lch fch z0 acc).ok = 1 ∧
      Refine.StarkVerifier.RepExt t
        (verifyShardsWithFloorG G 1 S H Prf N i inp lch fch z0 acc).lastAcc out ∧
      ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 S H Prf N i inp lch fch z0 acc).2, e ∈ log := by
  obtain ⟨ext, hok, hrep, hlg⟩ := verify_shards_fixed_refinesGF hs callees hmono cap hh wh hp wp
    hn wn hPinsSmall hi hInpLen hz hl hf ha ob hb hsamp
  rw [← verifyShardsWithFloorGF_64 G]
  exact ⟨ext, hok, hrep, hlg (Nat.le_refl 64)⟩

/-! ## Section 4: Fixed-Key Batch Controller (`FixedBatch` Lift) -/

/-- The claims returned by `FixedIxvmKey::verify_batch_fixed(batch)` under `ObsFnV6 s.world G`
always represent `batchClaims B.headers` in the final heap, independent of `G`, fuel, or policy
checks. Directly discharges the `hcl` premise of
`RefineG.AggrSlice.verify_child_fixed_observedGF`. -/
theorem verify_batch_fixed_claimsG {s : Source F} {G : ByteOracleFn}
    {B : BatchProof} {bv found : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : FixedBatch.check s = true) (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (rep : Refine.RepBatch h B bv)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs log) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) found := by
  obtain ⟨xH, xM, xP, xN, hval, hH, -, -, -⟩ := rep
  rcases Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_fixed».obsG
      (FixedBatch.lookups checked).2 rfl ob with
    ⟨hv, mv, pv, nv, vCnt, m2, csCnt, lCnt, vLen, m1, csLen, lLen, vBnd, m3, csBnd, lBnd,
      vBud, m4, csBud, lBud, vLP, vLH, m5, csLP, lLP, m6, csLH, lLH, vPr, m7, csPr, lPr,
      vW, m8, csW, lW, vU, mu, csU, lU, m10, csCh, lCh, z, l, f, input, acc, m11, csAcc, lAcc,
      total, m12, csSh, lSh, vZ, m13, csZ, lZ, csCl, lCl,
      hbat, eLen, eCnt, -, eBnd, -, eBud, -, eLP, eLH, -, ePr, -, eW, -, eU, -,
      eCh, eAcc, eSh, eZ, -, eCl, -, -⟩
  rw [hval] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have ext13 : Heap.Extends h m13 :=
    (obsFnG_v6_heap_extends eLen).trans <| (obsFnG_v6_heap_extends eCnt).trans <|
    (obsFnG_v6_heap_extends eBnd).trans <| (obsFnG_v6_heap_extends eBud).trans <|
    (obsFnG_v6_heap_extends eLP).trans <| (obsFnG_v6_heap_extends eLH).trans <|
    (obsFnG_v6_heap_extends ePr).trans <| (obsFnG_v6_heap_extends eW).trans <|
    (obsFnG_v6_heap_extends eU).trans <| (obsFnG_v6_heap_extends eCh).trans <|
    (obsFnG_v6_heap_extends eAcc).trans <| (obsFnG_v6_heap_extends eSh).trans <|
    obsFnG_v6_heap_extends eZ
  have eCl0 : ObsFn W "StarkVerifier::batch_claims" [xH] m13 found h' csCl :=
    drop_sharedG shared (by decide) (by decide) eCl
  obtain ⟨ext, hcl⟩ := Refine.StarkVerifier.batch_claims_refines
    Refine.StarkVerifier.concatClaims_leaf B.headers
    (Refine.StarkVerifier.repHeaders_mono ext13 (Refine.StarkVerifier.repHeaders_of_rep hH)) eCl0
  exact ⟨ext13.trans ext, hcl⟩

/-- Oracle-parametric twin of `Refine.Aggr.FixedBatch.Steps`, tracking the sub-logs of
`FixedIxvmKey::batch_challenges_fixed` and `FixedIxvmKey::verify_shards_fixed`. -/
def StepsG (s : Source F) (G : ByteOracleFn) (B : BatchProof) (h h' : Heap F)
    (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∃ (hv mv pv nv z l f input acc total : SourceValue F)
    (m3 m4 m8 mu m10 m11 m12 m13 : Heap F)
    (bounds budget widths unseg challenges messages shards zero : List (Call F))
    (lBnd lBud lW lU lCh lSh : List V6Entry),
    Refine.RepShardHeaderList h B.headers hv ∧ Refine.RepBatchMessageList h B.messages mv ∧
    Refine.RepProofList h B.proofs pv ∧ Refine.RepOpenedRound h B.pinned nv ∧
    ObsFnV6 s.world G "FixedIxvmKey::assert_batch_bounds_fixed" [hv] h (.field 1) m3 bounds lBnd ∧
    ObsFnV6 s.world G "FixedIxvmKey::assert_row_budget_fixed" [hv] m3 (.field 1) m4 budget lBud ∧
    ObsFnV6 s.world G "FixedIxvmKey::assert_closure_widths_ok_fixed"
      [hv, mv] m4 (.field 1) m8 widths lW ∧
    ObsFnV6 s.world G "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed"
      [hv] m8 (.field 1) mu unseg lU ∧
    ObsFnV6 s.world G "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] mu
      (.tuple [z, l, f, input]) m10 challenges lCh ∧
    ObsFn W "StarkVerifier::messages_acc" [.tuple [.field 0, .field 0, .field 0], mv, l, f]
      m10 acc m11 messages ∧
    ObsFnV6 s.world G "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, .field 0, input, z, l, f, acc] m11 total m12 shards lSh ∧
    ObsFn W "StarkVerifier::ext_is_zero" [total] m12 (.field 1) m13 zero ∧
    Heap.Extends m13 h' ∧
    bounds ⊆ cs ∧ budget ⊆ cs ∧ widths ⊆ cs ∧ unseg ⊆ cs ∧
    challenges ⊆ cs ∧ messages ⊆ cs ∧ shards ⊆ cs ∧ zero ⊆ cs ∧
    lCh <:+: log ∧ lSh <:+: log

/-- Oracle-parametric twin of `Refine.Aggr.FixedBatch.body`. -/
theorem fixed_batch_bodyG {s : Source F} {G : ByteOracleFn}
    {B : BatchProof} {bv found : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : FixedBatch.check s = true) (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (lengths : FixedBatch.lengthCheck s = true) (rep : Refine.RepBatch h B bv)
    (ok : Refine.ProofDes.BatchProofOk 1 B)
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs log) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) found ∧
      shardHeaderListLen B.headers ≠ 0 ∧ shardHeaderListLen B.headers ≤ 65536 ∧
      shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
      assertClosurePairs B.messages u64Zero u64Zero 0 = 1 ∧ StepsG s G B h h' cs log := by
  obtain ⟨xH, xM, xP, xN, hval, hH, hM, hP, hN⟩ := rep
  rcases Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_fixed».obsG
      (FixedBatch.lookups checked).2 rfl ob with
    ⟨hv, mv, pv, nv, vCnt, m2, csCnt, lCnt, vLen, m1, csLen, lLen, vBnd, m3, csBnd, lBnd,
      vBud, m4, csBud, lBud, vLP, vLH, m5, csLP, lLP, m6, csLH, lLH, vPr, m7, csPr, lPr,
      vW, m8, csW, lW, vU, mu, csU, lU, m10, csCh, lCh, z, l, f, input, acc, m11, csAcc, lAcc,
      total, m12, csSh, lSh, vZ, m13, csZ, lZ, csCl, lCl,
      hbat, eLen, eCnt, _, eBnd, rfl, eBud, rfl, eLP, eLH, hLeq, ePr, _, eW, rfl, eU, rfl,
      eCh, eAcc, eSh, eZ, rfl, eCl, trace, hlog⟩
  rw [hval] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have headers := Refine.StarkVerifier.repHeaders_of_rep hH
  obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.lenHeaders_leaf Refine.StarkVerifier.RepHeader headers
    (drop_sharedG lengths (by decide) (by decide) eLen)
  obtain ⟨rfl, hcntVal, hcntOk⟩ := Refine.StarkVerifier.assert_shard_count_ok_refines
    (drop_sharedG shared (by decide) (by decide) eCnt)
  have ⟨ne, cap⟩ : ((headersL B.headers).length : F).val ≠ 0 ∧
      ((headersL B.headers).length : F).val ≤ 65536 := by
    simpa [Refine.StarkVerifier.shardCountOk] using hcntOk
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnB : (headersL B.headers).length < countBound := ok.1.1
  have hpB : (proofsL B.proofs).length < countBound := ok.2.2.1.1
  have hnp : (headersL B.headers).length < p := by omega
  rw [ZMod.val_natCast_of_lt hnp] at ne cap
  have ext4 := (obsFnG_v6_heap_extends eBnd).trans (obsFnG_v6_heap_extends eBud)
  obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.lenProofs_leaf Refine.StarkVerifier.RepProof
    (Refine.StarkVerifier.repProofs_mono ext4 (Refine.StarkVerifier.repProofs_of_rep hP))
    (drop_sharedG lengths (by decide) (by decide) eLP)
  obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.lenHeaders_leaf Refine.StarkVerifier.RepHeader
    (Refine.StarkVerifier.repHeaders_mono ext4 headers)
    (drop_sharedG lengths (by decide) (by decide) eLH)
  have eq : (proofsL B.proofs).length = (headersL B.headers).length :=
    natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  obtain ⟨rfl, _, pairs⟩ := Refine.StarkVerifier.assert_closure_pairs_refines
    (Refine.StarkVerifier.repMessages_mono ext4 (Refine.StarkVerifier.repMessages_iff_rep.2 hM))
    (drop_sharedG shared (by decide) (by decide) ePr)
  have ext13 := (((((ext4.trans (obsFnG_v6_heap_extends eW)).trans
    (obsFnG_v6_heap_extends eU)).trans (obsFnG_v6_heap_extends eCh)).trans
    (obsFnG_v6_heap_extends eAcc)).trans (obsFnG_v6_heap_extends eSh)).trans
    (obsFnG_v6_heap_extends eZ)
  obtain ⟨ext, claims⟩ := Refine.StarkVerifier.batch_claims_refines
    Refine.StarkVerifier.concatClaims_leaf B.headers
    (Refine.StarkVerifier.repHeaders_mono ext13 headers)
    (drop_sharedG shared (by decide) (by decide) eCl)
  rw [Refine.StarkVerifier.shardHeaderListLen_eq, Refine.StarkVerifier.shardProofListLen_eq]
  refine ⟨ext13.trans ext, claims, ne, cap, eq, pairs, ?_⟩
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hH, hM, hP, hN, eBnd, eBud, eW, eU, eCh,
    drop_sharedG shared (by decide) (by decide) eAcc, eSh,
    drop_sharedG shared (by decide) (by decide) eZ, ext,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  any_goals (intro x hx; rw [trace]; simp [hx])
  · rw [hlog]; solve_log_infix
  · rw [hlog]; solve_log_infix

private theorem tableFacts_of_obs {s : Source F} {tbl : FlatIxvmTables} {kb : ByteArray}
    {B : BatchProof} {h m3 m4 m8 : Heap F} {hv mv : SourceValue F}
    {bounds widths : List (Call F)}
    (checked : FixedPolicy.sourceChecks s tbl = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (key : checkKey kb = true) (table : tableFor kb = some tbl)
    (valid : Refine.ProofDes.BatchProofOk 1 B)
    (hh : Refine.RepShardHeaderList h B.headers hv)
    (hm : Refine.RepBatchMessageList h B.messages mv)
    (ext4 : Heap.Extends h m4)
    (obBnd : ObsFn s.world "FixedIxvmKey::assert_batch_bounds_fixed" [hv] h (.field 1) m3 bounds)
    (obW : ObsFn s.world "FixedIxvmKey::assert_closure_widths_ok_fixed"
      [hv, mv] m4 (.field 1) m8 widths) :
    FixedBatch.TableFacts tbl B := by
  have ck := checked
  simp only [FixedPolicy.sourceChecks, Bool.and_eq_true, and_assoc] at ck
  obtain ⟨inputs, scan, rom, widthsOk, rowsOk, weight, bounded, _⟩ := ck
  have ok := FixedInputs.checked inputs
  have wc : FixedPolicy.check s tbl = true := by simp [FixedPolicy.check, ok, scan, rom, widthsOk]
  obtain ⟨w, m, _, -, obScan, -, -, -, finish⟩ := FixedWidths.result widthsOk
    (Refine.repShardHeaderList_mono ext4 hh)
    (Refine.repBatchMessageList_mono ext4 hm) valid.2.1.1 obW
  have ok' := ok
  simp only [FixedLookup.check, Bool.and_eq_true] at ok'
  obtain ⟨-, hwfst, hwsnd⟩ := finish _
    (FixedRom.widths rom (FixedMaps.count ok'.1.1.1.1.1) (FixedPolicy.rows wc) obScan)
  obtain ⟨_, k, found, _, checks⟩ := checkKey_spec.mp key
  rw [table] at found
  cases found
  have keyFacts := checks
  simp only [keyChecks, Bool.and_eq_true] at keyFacts
  obtain ⟨ws, hw⟩ := fixedRowWeightsWithRom_of_cover keyFacts.1.1.1.2
  refine ⟨⟨ws, hw, FixedRows.rows rowsOk shared checks hw
      (Refine.StarkVerifier.repHeaders_of_rep hh) obBnd ?_⟩,
    ne_of_eq_of_ne hwfst (by decide), hwsnd⟩
  intro a b wv calls _ ob
  obtain ⟨ws', eq, rep⟩ := FixedWeights.weights weight bounded
    (FixedMaps.count ok'.1.1.1.1.1) (FixedPolicy.weights checked) ob
  rw [hw] at eq
  cases eq
  exact rep

private theorem preambleInputs_of_claimsTotal {kb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof}
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (wfH : Refine.ProofDes.ShardHeaderListWf countBound B.headers)
    (cap : shardHeaderListLen B.headers ≤ 65536)
    (pairs : assertClosurePairs B.messages u64Zero u64Zero 0 = 1)
    (claims : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (facts : FixedBatch.TableFacts tbl B) :
    (∀ hd ∈ headersL B.headers, Refine.StarkVerifier.HeaderOk hd) ∧
      Refine.StarkVerifier.MessagesOk B.messages ∧
      Refine.Transcript.BatchInputOk (sys kb).transcriptLimbs
        (optCommitCap (sys kb).prepCommit) B.headers B.messages := by
  obtain ⟨hSok, _, _, hTlLen, hCapLen⟩ := readSystem_extra_ok hk
  have shapes := FixedBudget.shapes facts (FixedBudget.count_eq valid hk table)
  have hCircLt : (sys kb).circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have size : ∀ hd ∈ headersL B.headers,
      hd.active.toL.length < 2 ^ 16 ∧ hd.logDegrees.toL.length < 2 ^ 16 := by
    intro hd hm
    have hb := shardRowsCheck_bounds _ _ _ (shapes hd hm)
    rw [Refine.StarkVerifier.circuitRowWeights_len, circuitsL_toL] at hb
    exact ⟨by omega, by omega⟩
  have hpairs := closurePairsBoundsLeaf_closed (ne_of_eq_of_ne pairs (by decide))
  refine ⟨?_, ⟨by omega, fun m hm => by have := hpairs.2 m hm; omega⟩, ?_⟩
  · intro hd hm
    exact ⟨lt_trans (size hd hm).2 (by decide), (wfH.2 hd hm).2.2.1.2,
      (Refine.StarkVerifier.header_claimsOk_of_batch claims).1 hd hm⟩
  · refine Refine.StarkVerifier.batchInputOk_of_bounds (S := sys kb) hTlLen hCapLen
      (by rw [← Refine.StarkVerifier.shardHeaderListLen_eq]; exact cap) (fun hd hm => ?_) claims hpairs
    obtain ⟨d, hdEq, _⟩ := (wfH.2 hd hm).2.1
    exact ⟨(size hd hm).1, (size hd hm).2, by rw [hdEq]; rfl⟩

/-- Lenient oracle-parametric twin of `Refine.Aggr.FixedBatch.Calculations`. -/
structure CalculationsGF (G : ByteOracleFn) (fuel : Nat) (kb : ByteArray)
    (B : BatchProof) : Prop where
  budget : rowBudgetOk (sys kb) B.headers = 1
  challenges : (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).ok = 1
  messages :
    (messagesAcc extZero B.messages
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).fch).ok = 1
  accepted :
    let bch := batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned
    let mAcc := messagesAcc extZero B.messages bch.lch bch.fch
    (verifyShardsWithFloorGF G fuel 1 (sys kb) B.headers B.proofs B.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).ok = 1
  balanced :
    let bch := batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned
    let mAcc := messagesAcc extZero B.messages bch.lch bch.fch
    extIsZero (verifyShardsWithFloorGF G fuel 1 (sys kb) B.headers B.proofs B.pinned 0
      bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).lastAcc = 1

/-- Strict oracle-parametric twin of `Refine.Aggr.FixedBatch.Calculations`. -/
structure CalculationsG (G : ByteOracleFn) (kb : ByteArray) (B : BatchProof) : Prop where
  budget : rowBudgetOk (sys kb) B.headers = 1
  challenges : (WireBridgeG.FixedChild.challengeG G (sys kb) B).ok = 1
  messages : (WireBridgeG.FixedChild.initialG G (sys kb) B).ok = 1
  accepted : (WireBridgeG.FixedChild.totalG G (sys kb) B).ok = 1
  balanced : extIsZero (WireBridgeG.FixedChild.totalG G (sys kb) B).lastAcc = 1

/-- Upgrade `CalculationsGF G fuel kb B` to `CalculationsG G kb B` whenever `fuel ≤ 64`. -/
theorem CalculationsGF.toStrict {G : ByteOracleFn} {fuel : Nat} {kb : ByteArray}
    {B : BatchProof} (c : CalculationsGF G fuel kb B) (hle : fuel ≤ 64) :
    CalculationsG G kb B := by
  have hbch : WireBridgeG.FixedChild.challengeG G (sys kb) B =
      batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned :=
    batchChallengesGF_eq_pureG_of_le hle (ne_of_eq_of_ne c.challenges (by decide))
  have htot : WireBridgeG.FixedChild.totalG G (sys kb) B =
      let bch := batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned
      let mAcc := messagesAcc extZero B.messages bch.lch bch.fch
      verifyShardsWithFloorGF G fuel 1 (sys kb) B.headers B.proofs B.pinned 0
        bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc := by
    unfold WireBridgeG.FixedChild.totalG WireBridgeG.FixedChild.initialG
    rw [hbch]
    exact verifyShardsWithFloorGF_eq_pureG_of_le hle (by exact ne_of_eq_of_ne c.accepted (by decide))
  refine ⟨c.budget, by rw [hbch]; exact c.challenges, ?_,
    by rw [htot]; exact c.accepted, by rw [htot]; exact c.balanced⟩
  unfold WireBridgeG.FixedChild.initialG
  rw [hbch]
  exact c.messages

/-- Oracle-parametric refinement of `FixedIxvmKey::verify_batch_fixed` targeting the fixed-key
table facts, lenient `CalculationsGF`, and query-log inclusion for both `batchChallengesGWithLog`
and `verifyShardsWithFloorGWithLog` (without requiring generic-mirror weight/width compatibility). -/
theorem fixed_batch_calculationsGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables} {P : TracePred}
    {B : BatchProof} {bv found : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : FixedBatch.check s = true) (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (lengths : FixedBatch.lengthCheck s = true)
    (policy : FixedPolicy.sourceChecks s tbl = true)
    (budgetOk : FixedBudget.check s tbl (sys kb) = true)
    (shardLoopOk : FixedShardLoop.check s = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P)
    (rep : Refine.RepBatch h B bv) (ok : Refine.ProofDes.BatchProofOk 1 B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) found ∧
      shardHeaderListLen B.headers ≠ 0 ∧ shardHeaderListLen B.headers ≤ 65536 ∧
      shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
      assertClosurePairs B.messages u64Zero u64Zero 0 = 1 ∧
      FixedBatch.TableFacts tbl B ∧ CalculationsGF G fuel kb B ∧
      (fuel ≤ 64 →
        (∀ e ∈ (batchChallengesGWithLog G (sys kb) B.headers B.messages B.pinned).2, e ∈ log) ∧
        let bch := WireBridgeG.FixedChild.challengeG G (sys kb) B
        let mAcc := WireBridgeG.FixedChild.initialG G (sys kb) B
        ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 (sys kb) B.headers B.proofs B.pinned 0
          bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).2, e ∈ log) := by
  obtain ⟨extAll, hclaims, hne, hcap, hcount, hpairs, steps⟩ :=
    fixed_batch_bodyG checked shared lengths rep ok ob
  obtain ⟨hv, mv, pv, nv, z, l, f, input, acc, total, m3, m4, m8, mu, m10, m11, m12, m13,
    bounds, budget, widths, unseg, challenges, messages, shards, zero,
    lBnd, lBud, lW, lU, lCh, lSh,
    hh, hm, hp, hn, eBnd, eBud, eW, eU, eCh, eAcc, eSh, eZ, _,
    -, -, -, -, subC, -, subS, -, infC, infS⟩ := steps
  have ext3 := obsFnG_v6_heap_extends eBnd
  have ext4 := ext3.trans (obsFnG_v6_heap_extends eBud)
  have obBnd0 := drop_policyG policyFree (by decide) eBnd
  have obBud0 := drop_policyG policyFree (by decide) eBud
  have obW0 := drop_policyG policyFree (by decide) eW
  have facts := tableFacts_of_obs policy shared valid table ok hh hm ext4 obBnd0 obW0
  have maps : FixedMaps.check s tbl = true := by
    simp only [FixedPolicy.sourceChecks, Bool.and_eq_true] at policy
    have lk := FixedInputs.checked policy.1.1.1.1.1.1.1.1.1.1.1
    simp only [FixedLookup.check, Bool.and_eq_true] at lk
    exact lk.1.1.1.1.1
  have hbud := FixedBudget.result budgetOk maps valid table hk ok facts
    (Refine.repShardHeaderList_mono ext3 hh) obBud0
  have ⟨hHok, hMok, hBinp⟩ := preambleInputs_of_claimsTotal valid table hk ok.1 hcap hpairs
    hClTotal facts
  have wfN : Refine.ProofDes.OpenedRoundWf countBound B.pinned := by
    rcases ok.2.2.2 with ⟨bad, _⟩ | ⟨_, good⟩
    · cases bad
    · exact good
  have hHlen : (headersL B.headers).length ≤ 65536 := by
    rwa [← Refine.StarkVerifier.shardHeaderListLen_eq]
  have extU := (ext4.trans (obsFnG_v6_heap_extends eW)).trans (obsFnG_v6_heap_extends eU)
  obtain ⟨hbchOk, hinp56, hpinsOk, hz, hl, hf, hi, hLogC⟩ := callees.batch_challenges_fixedG
    hHlen ok.1 hHok hMok hBinp wfN
    (Refine.repShardHeaderList_mono extU hh)
    (Refine.repBatchMessageList_mono extU hm)
    (Refine.repOpenedRound_mono extU hn)
    eCh (hb.mono subC) (hmono subC infC hsamp)
  have ext10 := extU.trans (obsFnG_v6_heap_extends eCh)
  rw [← Refine.StarkVerifier.extV_extZero, hl.1, hf.1] at eAcc
  obtain ⟨rfl, hmAccOk, hmAccEq, hmAccGood⟩ := Refine.StarkVerifier.messages_acc_refines
    B.messages Refine.StarkVerifier.extOk_zero hl.2 hf.2
    (Refine.StarkVerifier.repMessages_mono ext10 (Refine.StarkVerifier.repMessages_iff_rep.2 hm))
    eAcc
  have hSok : SysOk (sys kb) := (readSystem_extra_ok hk).1
  have hPinsSmall : ∀ pins ∈ roundL B.pinned,
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    rw [roundL_toL]
    exact (pinsInputOk_of_pinsOk hSok hHlen hpinsOk).2
  obtain ⟨_, htotOk, htotRep, hLogS⟩ := verify_shards_fixed_refinesGF shardLoopOk callees hmono
    (i := 0) (by simpa using hHlen)
    (Refine.repShardHeaderList_mono ext10 hh) ok.1.2
    (Refine.repProofList_mono ext10 hp) ok.2.2.1.2
    (Refine.StarkVerifier.repRound_iff_rep.2 (Refine.repOpenedRound_mono ext10 hn))
    wfN.2 hPinsSmall hi (by omega) hz hl hf ⟨hmAccEq, hmAccGood⟩
    (by simpa [natV] using eSh) (hb.mono subS) (hmono subS infS hsamp)
  obtain ⟨_, hzeroVal⟩ := Refine.StarkVerifier.extIsZero_leaf htotRep eZ
  have hbal : extIsZero (verifyShardsWithFloorGF G fuel 1 (sys kb) B.headers B.proofs B.pinned 0
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).input
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).lch
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).fch
      (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages
        (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).lch
        (batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned).fch).lastAcc).lastAcc =
      1 := by
    rcases Refine.StarkVerifier.extIsZero_bit _ with e | e
    · rw [e] at hzeroVal; simp [natV] at hzeroVal
    · exact e
  refine ⟨extAll, hclaims, hne, hcap, hcount, hpairs, facts,
    ⟨hbud, hbchOk, hmAccOk, htotOk, hbal⟩, ?_⟩
  intro hle
  have hbchEq : WireBridgeG.FixedChild.challengeG G (sys kb) B =
      batchChallengesGF G fuel (sys kb) B.headers B.messages B.pinned :=
    batchChallengesGF_eq_pureG_of_le hle (by omega)
  refine ⟨fun e he => infC.subset (hLogC hle e he), fun e he => ?_⟩
  dsimp only [WireBridgeG.FixedChild.initialG] at he
  rw [hbchEq] at he
  exact infS.subset (hLogS hle e he)

/-- Pure static-key compatibility check comparing the populated `FlatIxvmTables` row weights and
ROM widths against the generic mirror's `SysKey.circuits` policy checks. Only needed when
upgrading `fixed_batch_calculationsGF` to the generic mirror `verifyBatchWithFloorGF` (for
`RefineG.AggrSlice.VerifyBatchFixedLeafG`). -/
def fixedKeyMirrorCompat (tbl : FlatIxvmTables) (S : SysKey) : Bool :=
  lookupsCountOk S.circuits == 1 &&
  circuitCallPullsOk S.circuits == 1 &&
  assertNoForbiddenMemseg S.circuits == 1 &&
  !sysHasUnsegmentedRom S.circuits &&
  (match fixedRowWeightsWithRom tbl with
   | some ws =>
     let wl := natListToList ws
     let sl := natListToList (circuitRowWeights S.circuits)
     decide (sl.length = wl.length) && (sl.zip wl).all (fun pr => decide (pr.1 ≤ pr.2))
   | none => false) &&
  (let fl := natListToList (fixedRomWidths tbl)
   let sl := natListToList (systemRomWidths S.circuits)
   fl.all (fun w => sl.contains w) && decide (fl.length ≤ sl.length))

private theorem lrel_le_of_zip_all :
    ∀ {xs ys : List Nat}, xs.length = ys.length →
      (xs.zip ys).all (fun pr => decide (pr.1 ≤ pr.2)) = true →
      LRel (· ≤ ·) xs ys
  | [], [], _, _ => trivial
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, lrel_le_of_zip_all hlen hall.2⟩

private theorem shardRowsCheck_mono :
    ∀ {w₁ w₂ : NatList} (active lds : NatList),
      LRel (· ≤ ·) (natListToList w₁) (natListToList w₂) →
      (shardRowsCheck w₂ active lds).fst = 1 →
      (shardRowsCheck w₁ active lds).fst = 1 ∧
        (shardRowsCheck w₁ active lds).snd ≤ (shardRowsCheck w₂ active lds).snd
  | .nil, .nil, active, lds, _, h => by exact ⟨h, Nat.le_refl _⟩
  | .nil, .cons _ _, _, _, hr, _ => absurd hr id
  | .cons _ _, .nil, _, _, hr, _ => absurd hr id
  | .cons a₁ r₁, .cons a₂ r₂, active, lds, ⟨hle, hrest⟩, h => by
    cases active with
    | nil => simp [shardRowsCheck] at h
    | cons b arest =>
      unfold shardRowsCheck at h ⊢
      dsimp only at h ⊢
      by_cases hb : (b != 0 && b != 1) = true
      · simp [hb] at h
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hb0 : (b == 0) = true
      · simp only [hb0, ↓reduceIte] at h ⊢
        exact shardRowsCheck_mono arest lds hrest h
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases lds with
      | nil => simp at h
      | cons ld lrest =>
        dsimp only at h ⊢
        by_cases hld : ld > 32
        · simp [hld] at h
        simp only [hld, ↓reduceIte] at h ⊢
        obtain ⟨hf, hs⟩ := shardRowsCheck_mono arest lrest hrest h
        exact ⟨hf, Nat.add_le_add (Nat.mul_le_mul_right _ hle) hs⟩

private theorem batchRowsOk_mono {w₁ w₂ : NatList}
    (hle : LRel (· ≤ ·) (natListToList w₁) (natListToList w₂)) :
    ∀ (H : ShardHeaderList) {a₁ a₂ : Nat}, a₁ ≤ a₂ →
      batchRowsOk w₂ H a₂ = 1 → batchRowsOk w₁ H a₁ = 1
  | .nil, _, _, _, _ => rfl
  | .cons hd rest, a₁, a₂, ha, h => by
    unfold batchRowsOk at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨hf, hs⟩ := shardRowsCheck_mono hd.active hd.logDegrees hle hcond.1
      have hcond' : ((shardRowsCheck w₁ hd.active hd.logDegrees).fst == 1 &&
          decide (a₁ + (shardRowsCheck w₁ hd.active hd.logDegrees).snd ≤ maxBatchRows)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨hf, by omega⟩
      simp only [hcond', ↓reduceIte]
      exact batchRowsOk_mono hle rest (by omega) h
    · simp at h

private theorem mem_natListToList_iff_natInList :
    ∀ (xs : NatList) (x : Nat), natInList xs x = 1 ↔ x ∈ natListToList xs
  | .nil, _ => by simp [natInList, natListToList]
  | .cons y ys, x => by
    unfold natInList
    simp only [natListToList, List.mem_cons]
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp [heq]
    · rename_i hne
      simp only [beq_iff_eq] at hne
      rw [mem_natListToList_iff_natInList]
      simp [Ne.symm hne]

private theorem assertClosureWidthsLoop_mono {w₁ w₂ : NatList}
    (hsub : ∀ x, x ∈ natListToList w₁ → x ∈ natListToList w₂) :
    ∀ (ms : BatchMessageList) (pairs : Nat),
      (assertClosureWidthsLoop ms w₁ pairs).fst ≠ 0 →
      assertClosureWidthsLoop ms w₂ pairs = assertClosureWidthsLoop ms w₁ pairs
  | .nil, _, _ => rfl
  | .cons _ .nil, _, h => by simp [assertClosureWidthsLoop] at h
  | .cons pull (.cons _ rest), pairs, h => by
    cases hargs : pull.args with
    | cons _ r1 =>
      cases r1 with
      | cons pw r2 =>
        cases r2 with
        | cons _ r3 =>
          cases r3 with
          | nil =>
            unfold assertClosureWidthsLoop at h ⊢
            rw [hargs] at h ⊢
            dsimp only at h ⊢
            by_cases hin : natInList w₁ (glValBytes pw) = 1
            · have hin' : natInList w₂ (glValBytes pw) = 1 :=
                (mem_natListToList_iff_natInList w₂ _).2
                  (hsub _ ((mem_natListToList_iff_natInList w₁ _).1 hin))
              simp only [hin, hin', beq_self_eq_true, ↓reduceIte] at h ⊢
              exact assertClosureWidthsLoop_mono hsub rest (pairs + 1) h
            · simp [hin] at h
          | cons _ _ => simp [assertClosureWidthsLoop, hargs] at h
        | nil => simp [assertClosureWidthsLoop, hargs] at h
      | nil => simp [assertClosureWidthsLoop, hargs] at h
    | nil => simp [assertClosureWidthsLoop, hargs] at h

/-- Oracle-parametric lenient refinement of `FixedIxvmKey::verify_batch_fixed` against the generic
mirror `Refine.LenientG.verifyBatchWithFloorGF G fuel 1 (sys kb) B`, under the static-key
compatibility check `fixedKeyMirrorCompat tbl (sys kb) = true`, with
`CallsLogBase.verifyBatchWithFloorGWithLog` inclusion when `fuel ≤ 64`. -/
theorem verify_batch_fixed_refinesGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables} {P : TracePred}
    {B : BatchProof} {bv found : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : FixedBatch.check s = true) (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (lengths : FixedBatch.lengthCheck s = true)
    (policy : FixedPolicy.sourceChecks s tbl = true)
    (budgetOk : FixedBudget.check s tbl (sys kb) = true)
    (shardLoopOk : FixedShardLoop.check s = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (compat : fixedKeyMirrorCompat tbl (sys kb) = true)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P)
    (rep : Refine.RepBatch h B bv) (ok : Refine.ProofDes.BatchProofOk 1 B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (sys kb) B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (sys kb) B).claims found ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (sys kb) B).2, e ∈ log) := by
  obtain ⟨extAll, hclaims, hne, hcap, hcount, hpairs, facts, calcF, hlogs⟩ :=
    fixed_batch_calculationsGF checked shared lengths policy budgetOk shardLoopOk policyFree
      valid table hk callees hmono rep ok hClTotal ob hb hsamp
  simp only [fixedKeyMirrorCompat, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at compat
  obtain ⟨⟨⟨⟨⟨hlk, hcp⟩, hfm⟩, hunseg⟩, hwts⟩, ⟨hromSub, hromLen⟩⟩ := compat
  obtain ⟨ws, hws, hrowsWs⟩ := facts.rows
  rw [hws] at hwts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwts
  have hrows : batchRowsOk (circuitRowWeights (sys kb).circuits) B.headers 0 = 1 :=
    batchRowsOk_mono (lrel_le_of_zip_all hwts.1 hwts.2) B.headers (Nat.le_refl 0) hrowsWs
  have hromSub' : ∀ x, x ∈ natListToList (fixedRomWidths tbl) →
      x ∈ natListToList (systemRomWidths (sys kb).circuits) := by
    intro x hx
    simpa [List.contains_iff_mem] using List.all_eq_true.mp hromSub x hx
  have hcwEq := assertClosureWidthsLoop_mono hromSub' B.messages 0 facts.widths
  have hlenLe : natListLen (fixedRomWidths tbl) ≤ natListLen (systemRomWidths (sys kb).circuits) := by
    rwa [WireBridge.natListLen_eq, WireBridge.natListLen_eq]
  have hcntFalse : ¬ ((shardHeaderListLen B.headers == 0 ||
      decide (shardHeaderListLen B.headers > 65536)) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  have hcwFalse : ¬ (((assertClosureWidthsLoop B.messages (systemRomWidths (sys kb).circuits) 0).fst == 0 ||
      decide ((assertClosureWidthsLoop B.messages (systemRomWidths (sys kb).circuits) 0).snd >
        shardHeaderListLen B.headers * natListLen (systemRomWidths (sys kb).circuits))) = true) := by
    rw [hcwEq]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    exact ⟨facts.widths, Nat.not_lt.mpr (le_trans facts.count (Nat.mul_le_mul_left _ hlenLe))⟩
  have hunsegOk : assertUnsegmentedRomShardsOk (sys kb).circuits B.headers = 1 := by
    simp [assertUnsegmentedRomShardsOk, hunseg]
  have hbud : rowBudgetOkWithFloor 1 (sys kb) B.headers = 1 := calcF.budget
  have hmir : verifyBatchWithFloorGF G fuel 1 (sys kb) B =
      { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloorGF
    simp [hcntFalse, hcount, hlk, hcp, hrows, hbud, hpairs, hfm, hcwFalse, hunsegOk,
      calcF.challenges, calcF.messages, calcF.accepted, calcF.balanced]
  refine ⟨extAll, by rw [hmir], by rw [hmir]; exact hclaims, ?_⟩
  intro hle e he
  obtain ⟨hlogC, hlogS⟩ := hlogs hle
  have hstrict := calcF.toStrict hle
  have hBchFst : (batchChallengesGWithLog G (sys kb) B.headers B.messages B.pinned).1 =
      WireBridgeG.FixedChild.challengeG G (sys kb) B :=
    (batchChallengesGWithLog_tracks (sys kb) B.headers B.messages B.pinned).val_eq G
  unfold verifyBatchWithFloorGWithLog at he
  simp only [hcntFalse, hcount, hlk, hcp, hrows, hbud, hpairs, hfm, hcwFalse, hunsegOk,
    Bool.false_eq_true, bne_self_eq_false, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte,
    mem_logBind_snd, hBchFst, hstrict.challenges, hstrict.messages, mem_logMap_snd] at he
  rcases he with he | he
  · exact hlogC e he
  · exact hlogS e he

/-- Discharges `RefineG.AggrSlice.VerifyBatchFixedLeafG` from `FixedCalleesG` and the static
source/key checks. -/
theorem verifyBatchFixedLeafG {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {kb : ByteArray} {tbl : FlatIxvmTables} {P : TracePred}
    (checked : FixedBatch.check s = true) (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (lengths : FixedBatch.lengthCheck s = true)
    (policy : FixedPolicy.sourceChecks s tbl = true)
    (budgetOk : FixedBudget.check s tbl (sys kb) = true)
    (shardLoopOk : FixedShardLoop.check s = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (compat : fixedKeyMirrorCompat tbl (sys kb) = true)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P) :
    VerifyBatchFixedLeafG s G fuel (sys kb) P where
  verify_batch_fixedG ok rep hClTotal ob hb hsamp :=
    (verify_batch_fixed_refinesGF checked shared lengths policy budgetOk shardLoopOk policyFree
      valid table hk compat callees hmono rep ok hClTotal ob hb hsamp).2

/-- Plugs `verifyBatchFixedLeafG` and `verify_batch_fixed_claimsG` directly into
`RefineG.AggrSlice.verify_child_fixed_observedGF`. -/
theorem verify_child_fixed_observedGF_of_callees {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {tbl : FlatIxvmTables} {dv key r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (FixedDispatch.closureOf FixedDispatch.Code.Aggregation.aggr_verify_child_fixed))
    (leafOk : FixedDispatch.checkLeaf s = true)
    (batchOk : FixedBatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (lengths : FixedBatch.lengthCheck s = true)
    (policy : FixedPolicy.sourceChecks s tbl = true)
    (budgetOk : FixedBudget.check s tbl (sys kb) = true)
    (shardLoopOk : FixedShardLoop.check s = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hsys : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (compat : fixedKeyMirrorCompat tbl (sys kb) = true)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  have hpin1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    simp only [FixedBudget.check, Bool.and_eq_true, beq_iff_eq] at budgetOk
    exact budgetOk.1.1.2
  exact verify_child_fixed_observedGF lookup leafOk batchOk shared hsys hpin1
    (verifyBatchFixedLeafG batchOk shared lengths policy budgetOk shardLoopOk policyFree
      valid table hsys compat callees hmono)
    hmono ob hb hsamp (fun hrepB hver => (verify_batch_fixed_claimsG batchOk shared hrepB hver).2)

/-! ## Section 5: Canonical Reconstruction, Child Dispatch, and Parent (`FixedDispatch` / `FixedParent` Lift) -/

private theorem batchProofWf_of_shardsGF {G : ByteOracleFn} {fuel : Nat} {S : SysKey}
    {B : BatchProof}
    (hn : shardHeaderListLen B.headers ≤ 65536)
    (hpl : shardProofListLen B.proofs = shardHeaderListLen B.headers)
    (hpr : assertClosurePairs B.messages u64Zero u64Zero 0 ≠ 0)
    (hch : (batchChallengesGF G fuel S B.headers B.messages B.pinned).ok ≠ 0)
    (hsh :
      let bch := batchChallengesGF G fuel S B.headers B.messages B.pinned
      let mAcc := messagesAcc extZero B.messages bch.lch bch.fch
      (verifyShardsWithFloorGF G fuel 1 S B.headers B.proofs B.pinned 0
        bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).ok ≠ 0)
    (hS : SysOk S) (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hcl : ClaimsShort (batchClaims B.headers))
    (wf : Refine.ProofDes.BatchProofOk S.params.pinning B) :
    Refine.ProofDes.BatchProofWf (2 ^ 32) S.params.pinning B := by
  obtain ⟨wfH, wfM, wfP, wfN⟩ := wf
  have fa := verifyShardsGF_accept _ _ _ _ _ hsh
  rw [Refine.StarkVerifier.shardHeaderListLen_eq] at hn
  rw [Refine.StarkVerifier.shardProofListLen_eq, Refine.StarkVerifier.shardHeaderListLen_eq] at hpl
  obtain ⟨hml, hargs⟩ := closurePairsBoundsLeaf_closed hpr
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL,
        pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro hp1
    have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
      rcases pinsOk_bit' S.circuits S.prepIndices B.headers B.pinned with e | e
      · exfalso; apply hch; simp [batchChallengesGF, hp1, e]
      · exact e
    exact (pinsInputOk_of_pinsOk hS hn hpo).2
  have hPinsOf : ∀ {pins}, (pins = .nil ∨ pins ∈ B.pinned.toL) →
      S.params.pinning = 1 →
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro pins hpm hp1
    rcases hpm with rfl | hm
    · exact ⟨by simp [ExtGlListList.toL], fun _ h => by simp [ExtGlListList.toL] at h⟩
    · exact hPinsAll hp1 pins hm
  refine ⟨⟨by omega, fun hd hm => ?_⟩, ⟨by omega, fun m hm => ?_⟩, ⟨by omega, fun q hm => ?_⟩, ?_⟩
  · obtain ⟨q, hq, sh, pins, hpm, hok⟩ := forall₂_left' fa hm
    obtain ⟨a1, a2, -⟩ :=
      shardBoundsLeafGF_closed G fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hm) (wfP.2 q hq) hok
    obtain ⟨-, hcap, -, hcw, hlt⟩ := wfH.2 hd hm
    have hsub : ∀ xs ∈ hd.claims.toL, xs ∈ (batchClaims B.headers).toL := by
      intro xs hx; rw [batchClaims_toL]; exact List.mem_flatMap.mpr ⟨hd, hm, hx⟩
    have hlen : hd.claims.toL.length < 2 ^ 32 := by
      have := length_le_flatMap' (f := fun hd : ShardHeader => hd.claims.toL) hm
      rw [← batchClaims_toL] at this; have := hcl.1; omega
    exact ⟨a1, hcap, a2, ⟨hlen, fun xs hx => ⟨hcl.2 xs (hsub xs hx), (hcw.2 xs hx).2⟩⟩, hlt⟩
  · obtain ⟨⟨-, hu⟩, hlt, hok, hgl⟩ := wfM.2 m hm
    exact ⟨⟨by rw [hargs m hm]; omega, hu⟩, hlt, hok, hgl⟩
  · obtain ⟨hd, hd_mem, sh, pins, hpm, hok⟩ := forall₂_right' fa hm
    exact (shardBoundsLeafGF_closed G fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hd_mem) (wfP.2 q hm)
      hok).2.2
  · rcases wfN with ⟨h0, hN⟩ | ⟨h1, hNw⟩
    · exact .inl ⟨h0, hN⟩
    · refine .inr ⟨h1, ?_⟩
      have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
        rcases pinsOk_bit' S.circuits S.prepIndices B.headers B.pinned with e | e
        · exfalso; apply hch; simp [batchChallengesGF, h1, e]
        · exact e
      obtain ⟨hl, hall⟩ := pinsOk_accept' _ _ _ _ hpo
      rw [← shardHeaderListLen_eq', ← roundL_toL] at hl
      refine ⟨by omega, fun ess hm => ?_⟩
      obtain ⟨hd, -, hsp⟩ := hall ess (by rwa [← roundL_toL])
      obtain ⟨hrows, hrow⟩ := shardPinsOk_accept' _ _ _ _ hsp
      have hc := hS.2.2.2.2.2.2.2.2.1
      rw [circuitsL_toL] at hc
      rw [← extssL_toL] at hrows
      refine ⟨by omega, fun es he => ⟨?_, ((hNw.2 ess hm).2 es he).2⟩⟩
      obtain ⟨c, hcm, o, e⟩ := hrow es (by rwa [← extssL_toL])
      have hw := hS.widths c (by rw [circuitsL_toL]; exact hcm)
      rw [extsL_toL, ← extGlListLen_eq', e]; unfold pinnedWidth; split <;> omega

/-- Oracle-parametric twin of `Refine.Aggr.FixedBatch.canonical`. -/
theorem canonicalG {G : ByteOracleFn} {kb cb : ByteArray} {B : BatchProof}
    (key : checkKey kb = true) (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : FixedBatch.ReadFacts cb B) (steps : CalculationsG G kb B) :
    ofBytes (FixedBatch.encoded B).data.toList = encodeBatchProof 1 B ∧
      readBatchProof 1 (ofBytes (FixedBatch.encoded B).data.toList) =
        { ok := 1, val := B, rest := .nil } := by
  obtain ⟨_, k, _, dec, checks⟩ := checkKey_spec.mp key
  simp only [keyChecks, Bool.and_eq_true] at checks
  obtain ⟨pin, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks checks.1.1.1.1.1
  have rel := readSystem_decodeKey kb dec hk
  have hp : (sys kb).params.pinning = 1 := by
    unfold sys
    rw [rel.1.2.2.2.2.2.2.2, pin]
    rfl
  obtain ⟨sysok, _, widths, _⟩ := readSystem_extra_ok hk
  have short : ClaimsShort (batchClaims B.headers) := by
    obtain ⟨c, one, width⟩ := r.one
    rw [(CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp r.same, one]
    rw [Refine.ProofDes.u64ListLen_eq] at width
    simp [ClaimsShort, U64ListList.toL, width]
  have w := batchProofWf_of_shardsGF (G := G) (fuel := 64) (S := sys kb) (B := B) r.cap r.count
    (by rw [r.pairs]; decide)
    (by rw [batchChallengesGF_64]; exact ne_of_eq_of_ne steps.challenges (by decide))
    (by
      dsimp only
      rw [verifyShardsWithFloorGF_64, batchChallengesGF_64]
      exact ne_of_eq_of_ne steps.accepted (by decide))
    sysok widths short (by rw [hp]; exact r.batch)
  rw [hp] at w
  have hb : ofBytes (FixedBatch.encoded B).data.toList = encodeBatchProof 1 B := by
    simpa [FixedBatch.encoded] using ofBytes_byteListToUInt8List (validBytes_encodeBatchProof w)
  refine ⟨hb, ?_⟩
  rw [hb]
  exact Refine.ProofDes.readBatchProof_encode le_rfl w

private theorem runG_of_calculationsG {G : ByteOracleFn} {kb cb : ByteArray} {B : BatchProof}
    (key : checkKey kb = true) (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : FixedBatch.ReadFacts cb B) (steps : CalculationsG G kb B)
    (klen : kb.size < 2 ^ 40) (plen : (FixedBatch.encoded B).size < 2 ^ 40) :
    WireBridgeG.FixedChild.RunG G kb cb (FixedBatch.encoded B) := by
  have parsed := (canonicalG key hk r steps).2
  have eq : proof (FixedBatch.encoded B) = B := by unfold proof; rw [parsed]
  have fit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes (FixedBatch.encoded B).data.toList) = true := by
    simp only [VerifierEntries.streamsFit, Bool.and_eq_true]
    have hcb : cb.size < 2 ^ 40 := by rw [r.size]; decide
    exact ⟨⟨streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using klen),
      streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using hcb)⟩,
      streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using plen)⟩
  obtain ⟨c, one, width⟩ := r.one
  exact ⟨hk, r.claimRead, by rw [parsed], fit,
    by rw [eq]; exact r.nonempty, by rw [eq]; exact r.cap, by rw [eq]; exact r.count,
    by rw [eq]; exact steps.budget, by rw [eq]; exact r.pairs, by rw [eq]; exact steps.challenges,
    by rw [eq]; exact steps.messages, by rw [eq]; exact steps.accepted,
    by rw [eq]; exact steps.balanced, by rw [eq]; exact r.same,
    by rw [one]; rfl, by rw [one]; exact width⟩

private theorem only_claim_eq {xs : U64ListList} (h : (aggrOnlyClaim xs).ok = 1) :
    xs = .cons (aggrOnlyClaim xs).claim .nil := by
  rcases xs with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · contradiction
  · rfl
  · contradiction

private theorem runG_output {G : ByteOracleFn} {kb cb : ByteArray} {B : BatchProof}
    {idx : Nat} {c : U64List} {out : SourceValue F}
    (read : FixedBatch.ReadFacts cb B) (claim : checkClaim idx cb = true)
    (same : batchClaims B.headers = .cons c .nil) (eq : out = wordsV (aggrClaimDigest c 2))
    (run : WireBridgeG.FixedChild.RunG G kb cb (FixedBatch.encoded B)) :
    ∃ d : Digest8, ClaimsFor8 idx d cb ∧ out = wordsV (digest32OfDigest8 d) ∧
      batchClaimsFp (pinnedBatchOf (FixedBatch.encoded B)).batch.preamble = [claimFp8 idx d] := by
  simp only [checkClaim, Bool.and_eq_true, beq_iff_eq] at claim
  obtain ⟨cs, hdec, hrel⟩ := readClaims_decodeClaims cb run.claimRead
  change ClaimsRel (claims cb) cs.toList at hrel
  rw [only_claim_eq run.only] at hrel
  rcases cs with ⟨_ | ⟨row, _ | ⟨row', rs⟩⟩⟩
  · contradiction
  · set cl := (aggrOnlyClaim (claims cb)).claim
    have hclFor : ClaimsFor8 idx (claimDigest cl 2) cb := by
      refine ⟨row, hdec, ?_⟩
      rw [fieldWords_rel hrel.1, run.width]
      change (aggrClaimField cl 0 : Fp) :: (aggrClaimField cl 1 : Fp) ::
        List.ofFn (claimDigest cl 2) = _
      rw [claim.1, claim.2, Nat.cast_one]
      rfl
    obtain ⟨a, ha, _, hcl⟩ := run.decoded
    have hpb : pinnedBatchOf (FixedBatch.encoded B) = a := by simp [pinnedBatchOf, ha]
    have hpre : batchClaimsFp (pinnedBatchOf (FixedBatch.encoded B)).batch.preamble =
        [claimFp8 idx (claimDigest cl 2)] := by
      obtain ⟨row₁, hd₁, he₁⟩ := hclFor
      have heq := Option.some.inj (hcl.symm.trans hd₁)
      rw [hpb, batchClaimsFp_eq, heq]
      simp [he₁]
    have hrows := (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp read.same
    have hdig : digest32OfDigest8 (claimDigest cl 2) = aggrClaimDigest cl 2 := claimDigest_spec cl 2
    refine ⟨claimDigest cl 2, hclFor, ?_, hpre⟩
    rw [hdig, show cl = c by
      unfold cl
      rw [← hrows, same]; rfl]
    exact eq
  · exact False.elim hrel.2

/-- Oracle-parametric twin of `WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_sizeLt`. -/
theorem verifyBatchBytesPinnedWeakOf_of_childAcceptedG_sizeLt (G : ByteOracleFn)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA
      (CompressWrapSpec.ofUInt8List kb.data.toList)
      (CompressWrapSpec.ofUInt8List cb.data.toList)
      (CompressWrapSpec.ofUInt8List pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hone : (aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen (aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨kind, hchild⟩ := hacc
  simp only [← ofBytes_eq_ofUInt8List] at hchild
  have hrest := Oracle.CallsLog.restDerivedBQG_weak_of_aggrChildG G hk hkey hbounds hchild hkb hpb
  rw [WireBridgeG.EntryBuffers.aggrVerifyChildBytesG_eq_entry G] at hchild
  have hroot := WireBridgeG.EntryBuffers.recursionEntryG_mirrorAccepts G hchild
  obtain ⟨hrel, -, -, -⟩ := WireBridgeG.Struct.verifyRootBytesWithFloorG_decoders G hroot hk
  have hcl := claimsAtMostOneOk_of_onlyClaim hrel hone hlen hclaim
  have h : verifyRootBytesStrictDerivedWeakG G 0 0 0 0 0 0 0 0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
      kb cb pb = true := by
    simp only [verifyRootBytesStrictDerivedWeakG,
      verifyRootBytesStrictDerivedQG, hk, hroot, hcl,
      restDerivedBQG, hrest, beq_self_eq_true, Bool.and_self]
  exact verifyBatchBytesPinnedWeakOf_of_strictDerivedG G h hk hkey hunseg hwt hbounds

/-- Oracle-parametric twin of `Refine.Aggr.FixedParent.Child`, tracking exact query-log inclusion
into `log` for both recursive and fixed-key leaf children (64-byte `B2M16`). -/
def ChildG (G : ByteOracleFn) (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words)
    (recursive : Bool) (od : Digest32Words) (log : List V6Entry) : Prop :=
  if recursive then
    ∃ k c p : ByteArray, b2m16Addr k.data.toList = ap.selfVkAddr ∧ c.size = 160 ∧
      BoundClaim ap.aggrIdx (k, c, p) ad od ∧
      verifyBatchBytesCoreG G 1
        (CompressWrapSpec.ofUInt8List k.data.toList)
        (CompressWrapSpec.ofUInt8List c.data.toList)
        (CompressWrapSpec.ofUInt8List p.data.toList) = 1 ∧
      (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
        (CompressWrapSpec.ofUInt8List k.data.toList)
        (CompressWrapSpec.ofUInt8List c.data.toList)
        (CompressWrapSpec.ofUInt8List p.data.toList)).2, e ∈ log) ∧
      (k.size < 2 ^ 40 → p.size < 2 ^ 40 → checkChildKey k 18 = true →
        WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G k c p = true)
  else
    ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
    ∃ (c : ByteArray) (B : BatchProof), FixedBatch.ReadFacts c B ∧
      (FixedBatch.encoded B).size = Refine.ProofDes.szBatch 1 B ∧
      (∀ e ∈ (batchChallengesGWithLog G (sys kb) B.headers B.messages B.pinned).2, e ∈ log) ∧
      (let bch := WireBridgeG.FixedChild.challengeG G (sys kb) B
       let mAcc := WireBridgeG.FixedChild.initialG G (sys kb) B
       ∀ e ∈ (verifyShardsWithFloorGWithLog G 1 (sys kb) B.headers B.proofs B.pinned 0
         bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).2, e ∈ log) ∧
      (Refine.ProofDes.szBatch 1 B < 2 ^ 40 →
        let p := FixedBatch.encoded B
        WireBridgeG.FixedChild.RunG G kb c p ∧
        WireBridgeG.FixedChild.acceptsG G kb c p = true ∧
        WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb c p = true ∧
        (∀ e ∈ Oracle.CallsLog.runGTrace G kb p, e ∈ log) ∧
        ∃ d : Digest8, ClaimsFor8 ap.verifyIdx d c ∧ od = digest32OfDigest8 d ∧
          batchClaimsFp (pinnedBatchOf p).batch.preamble = [claimFp8 ap.verifyIdx d])

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.recursive`, yielding the 64-byte `B2M16`
recursive-child witness with `verifyBatchBytesCoreG`, query-log inclusion, and weak pinned
verification. -/
theorem dispatch_recursive_resultG {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {ap : AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (code : FixedDispatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (claims : FixedClaims.check s = true)
    (hda : RepAddr64 h ap.selfVkAddr da) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (V : VerifyBatchAtLeafG G fuel P) (hmono : TracePredMono P) (hfuel : fuel ≤ 64)
    (obs : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [.field 1, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out h' cs log)
    (args : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    ∃ digest, out = wordsV digest ∧ WordsCanon digest ∧
      ∃ kb cb pb : ByteArray, b2m16Addr kb.data.toList = ap.selfVkAddr ∧ cb.size = 160 ∧
        BoundClaim ap.aggrIdx (kb, cb, pb) ad digest ∧
        verifyBatchBytesCoreG G 1
          (CompressWrapSpec.ofUInt8List kb.data.toList)
          (CompressWrapSpec.ofUInt8List cb.data.toList)
          (CompressWrapSpec.ofUInt8List pb.data.toList) = 1 ∧
        (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
          (CompressWrapSpec.ofUInt8List kb.data.toList)
          (CompressWrapSpec.ofUInt8List cb.data.toList)
          (CompressWrapSpec.ofUInt8List pb.data.toList)).2, e ∈ log) ∧
        (kb.size < 2 ^ 40 → pb.size < 2 ^ 40 → checkChildKey kb 18 = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true) := by
  have nonzero : (Value.field 1 : SourceValue F) ≠ .field 0 :=
    fun eq => one_ne_zero (Value.field.inj eq)
  cases Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_child_check_env_digest».obsG
      (FixedDispatch.lookups code).1 rfl obs with
  | n0 => exact (nonzero (by assumption)).elim
  | other v m segCalls segLog cv n chCalls chLog lenV a ls lenLog entryV b entryCalls entryLog
      unit e assertCalls assertLog allowed d digestCalls digestLog outCalls outLog
      seg channel chEq _ len lenEq entry idxEq read compare output trace hlog =>
    subst cv lenV entryV
    cases seg with
    | n0 => exact (nonzero (by assumption)).elim
    | other sys mid loadCalls loadLog onlyCalls onlyLog r child childCalls childLog
        _ load verify one segTrace segLogEq =>
      have loads : loadCalls ⊆ cs := fun x hx => by rw [trace, segTrace]; simp [hx]
      have csub : childCalls ⊆ cs := fun x hx => by rw [trace, segTrace]; simp [hx]
      have hinfChild : childLog <:+: log := by rw [hlog, segLogEq]; solve_log_infix
      have load0 : ObsFn W "Aggregation::aggr_load_sys" [.field 1, dv, da] h sys mid loadCalls :=
        drop_sharedG shared (by decide) (by decide) load
      obtain ⟨_, kb, _, ok, rep, pin⟩ := FixedLoader.load_sys_one hda load0 (args.mono loads)
      have verifyW : ObsFnV6 W G "Aggregation::aggr_verify_child"
          [sys, key] mid r child childCalls childLog :=
        obsFnG_of_sharedCalls shared (List.mem_append_left _ (by decide)) verify
      obtain ⟨_, seen⟩ := verify_child_observedGF V hmono verifyW (args.mono csub) ok rep
        (hmono csub hinfChild hsamp)
      obtain ⟨cb, bound, good, rest, rows, single⟩ := seen.single
      have one0 := drop_sharedG claims (by decide) (by decide) one
      have ch0 := drop_sharedG claims (by decide) (by decide) channel
      have len0 := drop_sharedG claims (by decide) (by decide) len
      have entry0 := drop_sharedG claims (by decide) (by decide) entry
      have read0 := drop_sharedG claims (by decide) (by decide) read
      have cmp0 := drop_sharedG claims (by decide) (by decide) compare
      have out0 := drop_sharedG claims (by decide) (by decide) output
      obtain ⟨rfl, c, row, hc, width, _, _⟩ := FixedClaims.observed_width bound good rest rows
        one0 ch0.heap_extends len0 (by decide)
      obtain ⟨rfl, hch, cch⟩ := Refine.Aggr.claim_field (by unfold Canon; decide) hc ch0
      obtain ⟨rfl, hent, cent⟩ := Refine.Aggr.claim_field (by unfold Canon; decide) hc entry0
      obtain ⟨rfl, rfl, can⟩ := Refine.Aggr.claim_digest (by unfold Canon; decide) hc read0
      obtain ⟨eq, rfl, _⟩ := digest_proj cmp0
      obtain ⟨_, hout, co⟩ := Refine.Aggr.claim_digest (by unfold Canon; decide) hc out0
      have same := Option.some.inj ((Refine.absU64ListList_sound rows).symm.trans
        (Refine.absU64ListList_sound row))
      obtain ⟨size, batch⟩ := single c same width.le
      rw [width] at size
      obtain ⟨rok, _, _, pb, _, _, _, _, coreF, hlogCore⟩ := batch
      have core : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
          (ofBytes pb.data.toList) = 1 := by
        rw [verifyBatchBytesCoreGF_eq_pureG_of_le hfuel (by omega)]
        exact coreF
      have oneStrict : (readClaims (ofBytes cb.data.toList)).val = .cons c .nil := by
        rw [Refine.SysDes.readClaims_of_lax good rest (by
          simpa only [Array.length_toList, ByteArray.size] using
            (show cb.size < 2 ^ 35 by rw [size]; decide))]
        exact same
      have hcBound := recursive_claim (kb := kb) (pb := pb) rok oneStrict width
        (natCast_inj cch (by unfold Canon; decide) (Value.field.inj hch.symm))
        (natCast_inj cent idx (Value.field.inj hent.symm))
        (proj8_wordsV can adOk eq)
      have core' : verifyBatchBytesCoreG G 1
          (CompressWrapSpec.ofUInt8List kb.data.toList)
          (CompressWrapSpec.ofUInt8List cb.data.toList)
          (CompressWrapSpec.ofUInt8List pb.data.toList) = 1 := by
        simpa only [← ofBytes_eq_ofUInt8List] using core
      have hlogCore' : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
          (CompressWrapSpec.ofUInt8List kb.data.toList)
          (CompressWrapSpec.ofUInt8List cb.data.toList)
          (CompressWrapSpec.ofUInt8List pb.data.toList)).2, e ∈ log := by
        intro e he
        simp only [← ofBytes_eq_ofUInt8List] at he
        exact hinfChild.subset (hlogCore hfuel e he)
      refine ⟨aggrClaimDigest c 10, hout, co, kb, cb, pb, pin, size, hcBound, core', hlogCore',
        fun hkb hpb hchk => ?_⟩
      unfold checkChildKey at hchk
      cases hkDec : Cryptix.CertiFRI.P3.Wire.decodeKey kb with
      | none => simp [hkDec] at hchk
      | some k =>
        simp only [hkDec, Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨policy, segOk⟩, weights⟩, boundsOk⟩, lenOk⟩ := hchk
        have mirror : aggrVerifyChildBytesG G 1 (keyDigest kb.data.toList)
            (keyDigest kb.data.toList)
            (CompressWrapSpec.ofUInt8List kb.data.toList)
            (CompressWrapSpec.ofUInt8List cb.data.toList)
            (CompressWrapSpec.ofUInt8List pb.data.toList) = 1 := by
          unfold keyDigest
          simp only [← ofBytes_eq_ofUInt8List, aggrVerifyChildBytesG, ite_self,
            Refine.Aggr.digestWordsEqNat_self]
          exact core
        exact verifyBatchBytesPinnedWeakOf_of_childAcceptedG_sizeLt G ⟨1, mirror⟩ hkb hpb
          (by simp [aggrOnlyClaim, oneStrict]) (by simp [aggrOnlyClaim, oneStrict, width])
          hkDec policy segOk weights boundsOk lenOk

/-- Recursive-slot dispatch returning `ChildG G kb ap ad true digest log`. -/
theorem dispatch_recursiveG {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {ap : AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (code : FixedDispatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (claims : FixedClaims.check s = true)
    (hda : RepAddr64 h ap.selfVkAddr da) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (V : VerifyBatchAtLeafG G fuel P) (hmono : TracePredMono P) (hfuel : fuel ≤ 64)
    (obs : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [.field 1, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out h' cs log)
    (args : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    ∃ digest, out = wordsV digest ∧ WordsCanon digest ∧ ChildG G kb ap ad true digest log :=
  dispatch_recursive_resultG code shared claims hda idx adOk V hmono hfuel obs args hsamp

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.leaf`, extracting the public claim check
and `BatchObsG` observation with sub-log infix `clog <:+: log`. -/
theorem dispatch_leaf_obsG {s : Source F} {G : ByteOracleFn}
    {idx : Nat} {key dv da ai ad out : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (code : FixedDispatch.check s = true)
    (shared : FixedDispatch.checkLeaf s = true)
    (claims : FixedClaims.check s = true)
    (index : Canon idx)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∃ (cb : ByteArray) (c : U64List) (r : SourceValue F) (m : Heap F)
      (child : List (Call F)) (clog : List V6Entry),
      cb.size = 96 ∧ checkClaim idx cb = true ∧
      FixedChild.claims cb = .cons c .nil ∧ u64ListLen c = 10 ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      (readClaims (ofBytes cb.data.toList)).ok = 1 ∧
      RepU64ListList m (.cons c .nil) r ∧
      Heap.Extends m h' ∧ child ⊆ cs ∧ clog <:+: log ∧ BatchObsG s G dv cb r h m child clog := by
  obtain ⟨lookup, childLookup⟩ := FixedDispatch.lookups code
  cases Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_child_check_env_digest».obsG
      lookup rfl ob with
  | other => exact False.elim ((by assumption : (Value.field 0 : SourceValue F) ≠ .field 0) rfl)
  | n0 v m₁ first lFirst _ m₂ chCs lCh _ m₃ lenCs lLen _ m₄ entCs lEnt outCs lOut
      seg channel hchEq _ len hlenEq entry hentEq output hcsEq hlogEq =>
    cases seg with
    | other => exact False.elim ((by assumption : (Value.field 0 : SourceValue F) ≠ .field 0) rfl)
    | n0 _ _ r m child clog _ verify one hsegCs hsegLog =>
      subst hchEq hlenEq hentEq hcsEq hlogEq hsegCs hsegLog
      obtain ⟨_, cb, size, ok, rest, rows, batch⟩ :=
        verify_child_fixedG childLookup shared verify (hb.mono fun x hx => by simp [hx])
      have oneW := drop_sharedG claims (by decide) (by decide) one
      have chW := drop_sharedG claims (by decide) (by decide) channel
      have lenW := drop_sharedG claims (by decide) (by decide) len
      have entW := drop_sharedG claims (by decide) (by decide) entry
      have outW := drop_sharedG claims (by decide) (by decide) output
      obtain ⟨rfl, c, _, hc, width, size', oneRow⟩ :=
        FixedClaims.observed_width size ok rest rows oneW chW.heap_extends lenW (by decide)
      obtain ⟨rfl, hch, cch⟩ := Refine.Aggr.claim_field (by unfold Canon; decide) hc chW
      obtain ⟨rfl, hent, cent⟩ := Refine.Aggr.claim_field (by unfold Canon; decide) hc entW
      obtain ⟨_, digest, canon⟩ := Refine.Aggr.claim_digest (by unfold Canon; decide) hc outW
      have check : checkClaim idx cb = true := by
        simp only [checkClaim, oneRow, Bool.and_eq_true, beq_iff_eq]
        exact ⟨natCast_inj cch (by unfold Canon; decide) (Value.field.inj hch.symm),
          natCast_inj cent index (Value.field.inj hent.symm)⟩
      have strict := Refine.SysDes.readClaims_of_lax ok rest (by
        simpa only [Array.length_toList, ByteArray.size] using
          (show cb.size < 2 ^ 35 by rw [size']; decide))
      rw [← strict] at rows ok
      unfold FixedChild.claims at oneRow
      rw [oneRow] at rows
      exact ⟨cb, c, r, m, child, clog, size', check, oneRow, width, digest, canon, ok, rows,
        oneW.heap_extends.trans (chW.heap_extends.trans (lenW.heap_extends.trans
          (entW.heap_extends.trans outW.heap_extends))),
        fun x hx => by simp [hx], by solve_log_infix, batch⟩

/-- Fixed-key leaf-slot dispatch returning `ChildG G kb ap ad false od log` directly via
`WireBridgeG.FixedChild.RunG`, `acceptsG`, `fixedChild_pinnedWeak_of_acceptsG`, and
`Oracle.CallsLog.runGTrace` (no generic-mirror compatibility check required). -/
theorem dispatch_leafG {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedExecution.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (vi : Canon ap.verifyIdx)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P) (hfuel : fuel ≤ 64)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] h out h' cs log)
    (bound : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    ∃ od, out = wordsV od ∧ WordsCanon od ∧ ChildG G kb ap ad false od log := by
  simp only [FixedExecution.programChecks, FixedExecution.check, FixedPolicy.programChecks,
    FixedBatch.sourceChecks, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨hk, budgetOk⟩, ⟨⟨⟨⟨⟨⟨⟨code, readers⟩, claims⟩, shared⟩, batchOk⟩, lengths⟩, dig⟩,
    policy⟩⟩, ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, shardLoopOk⟩⟩ := checks
  rw [FixedBatch.tableDigest_eq table] at dig
  obtain ⟨cb, c, r, z, child, clog, size, claimOk, one, width, digest, can, read, row, _,
    subChild, infChild, batch⟩ := dispatch_leaf_obsG code readers claims vi ob bound
  have pin : ap.ixvmVkAddr = b2m16Addr kb.data.toList := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, assertion, _⟩ := batch
    exact fixedKeyDigest_eq_of_obsG dig hdv assertion
  obtain ⟨B, bv, found, m, t, vc, sc, lv, wf, rep, verify, fields, incl, infV, _, _, _, rows,
    hsameOf⟩ := fixed_batch_entryG batchOk shared batch
  have subVC : vc ⊆ cs := fun x hx => subChild (incl hx)
  have infVC : lv <:+: log := infV.trans infChild
  have hfound := (verify_batch_fixed_claimsG batchOk shared rep verify).2
  obtain ⟨rfl, sameLax, eqLax⟩ := hsameOf (batchClaims B.headers) hfound
  have sameEq := Option.some.inj ((Refine.absU64ListList_sound rows).symm.trans
    (Refine.absU64ListList_sound row))
  rw [sameEq] at sameLax eqLax
  have hsame : assertSameClaims (batchClaims B.headers) (FixedChild.claims cb) = 1 := by
    rw [one]; exact sameLax
  have hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) := by
    rw [eqLax]
    rw [Refine.ProofDes.u64ListLen_eq] at width
    simp [ClaimsTotalOk, U64ListList.toL, width]
  obtain ⟨_, _, hne, hcap, hcount, hpairs, tableFacts, calcF, hlogs⟩ :=
    fixed_batch_calculationsGF batchOk shared lengths policy budgetOk shardLoopOk policyFree
      valid table hk callees hmono rep wf hClTotal verify fields (hmono subVC infVC hsamp)
  have readFacts : FixedBatch.ReadFacts cb B :=
    ⟨size, ⟨c, one, width⟩, wf, read, hne, hcap, hcount, hpairs, hsame⟩
  have calcS := calcF.toStrict hfuel
  obtain ⟨canBytes, parsed⟩ := canonicalG valid hk readFacts calcS
  have encSize : (FixedBatch.encoded B).size = Refine.ProofDes.szBatch 1 B :=
    FixedBatch.canonical_size canBytes
  obtain ⟨hlogC, hlogS⟩ := hlogs hfuel
  refine ⟨aggrClaimDigest c 2, digest, can, pin, cb, B, readFacts, encSize,
    fun e he => infVC.subset (hlogC e he), fun e he => infVC.subset (hlogS e he), ?_⟩
  intro small
  have run : WireBridgeG.FixedChild.RunG G kb cb (FixedBatch.encoded B) :=
    runG_of_calculationsG valid hk readFacts calcS klen (by rwa [encSize])
  have hproofEq : proof (FixedBatch.encoded B) = B := by unfold proof; rw [parsed]
  have acc : WireBridgeG.FixedChild.acceptsG G kb cb (FixedBatch.encoded B) = true := by
    simp only [WireBridgeG.FixedChild.acceptsG, table]
    refine WireBridgeG.FixedChild.checkEntryG_iff.mpr ⟨run, ?_⟩
    rw [hproofEq]
    exact ⟨tableFacts.rows, tableFacts.widths, tableFacts.count⟩
  have weak : WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb
      (FixedBatch.encoded B) = true :=
    fixedChild_pinnedWeak_of_acceptsG G valid acc
  have htrace : ∀ e ∈ Oracle.CallsLog.runGTrace G kb (FixedBatch.encoded B), e ∈ log := by
    intro e he
    simp only [Oracle.CallsLog.runGTrace, hproofEq, List.mem_append] at he
    rcases he with he | he
    · exact infVC.subset (hlogC e he)
    · exact infVC.subset (hlogS e he)
  obtain ⟨d, hclaimFor, hdeq, hpreamble⟩ := runG_output readFacts claimOk eqLax digest run
  have dc : WordsCanon (digest32OfDigest8 d) :=
    ⟨(d 0).val_lt, (d 1).val_lt, (d 2).val_lt, (d 3).val_lt,
     (d 4).val_lt, (d 5).val_lt, (d 6).val_lt, (d 7).val_lt⟩
  exact ⟨run, acc, weak, htrace, d, hclaimFor, wordsV_inj can dc (digest.symm.trans hdeq), hpreamble⟩

/-- Oracle-parametric twin of `Refine.Aggr.FixedParent.child`, covering both fixed-key IxVM leaf
slots (`recursive = false`) and recursive aggregation slots (`recursive = true`). -/
theorem fixed_parent_observedGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words}
    {dv da key out : SourceValue F} {h t : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (checks : FixedExecution.programChecks s kb tbl = true)
    (policyFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (valid : checkKey kb = true) (table : tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (hda : RepAddr64 h ap.selfVkAddr da)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx) (auth : WordsCanon ad)
    (callees : FixedCalleesG s G fuel (sys kb) P) (hmono : TracePredMono P) (hfuel : fuel ≤ 64)
    (recursive : Bool)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
      [FixedParent.tag recursive, key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad]
      h out t cs log)
    (bound : FieldArgsBounded cs callBound) (hsamp : P cs log) :
    ∃ od, out = wordsV od ∧ WordsCanon od ∧ ChildG G kb ap ad recursive od log := by
  cases recursive with
  | false =>
    exact dispatch_leafG checks policyFree valid table klen hdv vi callees hmono hfuel ob bound hsamp
  | true =>
    simp only [FixedExecution.programChecks, FixedPolicy.programChecks, FixedBatch.sourceChecks,
      Bool.and_eq_true] at checks
    obtain ⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨code, _⟩, claims⟩, shared⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩ := checks
    exact dispatch_recursiveG code shared claims hda ai auth callees.verify_batch_atG hmono hfuel
      ob bound hsamp

/-! ## Section 6: Fixed-Key Aggregator Entry (`FixedEntry` Lift) -/

private theorem entry_blobG {s : Source F} {G : ByteOracleFn} {extra : List String}
    {vi ai aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop : SourceValue F}
    {mV mA h m1 mh mpd m2 m3 m4 m5 : Heap F}
    {cV cA cs1 csh cspd c2 c3 c4 c5 : List (Call F)}
    {lV lA ls1 lsh lspd l2 l3 l4 l5 : List V6Entry}
    (hsh : sharedCalls s MultiStarkSource.Aggregate.source
      (Refine.Aggr.FixedEntry.helpers ++ extra) = true)
    (ev1 : ObsFnV6 s.world G "StarkIO::read_byte_stream" [.field 3, aidx, .field 144] h vb m1 cs1 ls1)
    (evh : ObsFnV6 s.world G "B2M16::hash" [vb] m1 dh mh csh lsh)
    (evp : ObsFnV6 s.world G "B2M16::pack_digest" [dh] mh vpd mpd cspd lspd)
    (era1 : ObsFnV6 s.world G "Aggregation::aggr_read_address"
      [vb] mpd (.tuple [addr1, as1]) m2 c2 l2)
    (eu1 : ObsFnV6 s.world G "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3 l3)
    (era2 : ObsFnV6 s.world G "Aggregation::aggr_read_address"
      [as2] m3 (.tuple [addr2, as3]) m4 c4 l4)
    (eu2 : ObsFnV6 s.world G "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5 l5)
    (evi : ObsFnV6 s.world G "UInt64::to_field" [w1] m5 vi mV cV lV)
    (eai : ObsFnV6 s.world G "UInt64::to_field" [w2] mV ai mA cA lA) :
    ∃ blob : List UInt8, blob.length = 144 ∧ vpd = wordsV (b2m16KeyDigest blob) ∧
      RepAddr64 mA (allowedV64 blob) addr1 ∧ RepAddr64 mA (allowedA64 blob) addr2 ∧
      vi = natV (FixedAllowed.indexAt blob 64) ∧ ai = natV (FixedAllowed.indexAt blob 136) ∧
      Canon (FixedAllowed.indexAt blob 64) ∧ Canon (FixedAllowed.indexAt blob 136) :=
  FixedAllowed.entry_blob
    (drop_sharedG hsh (by decide) (by decide) ev1)
    (drop_sharedG hsh (by decide) (by decide) evh)
    (drop_sharedG hsh (by decide) (by decide) evp)
    (drop_sharedG hsh (by decide) (by decide) era1)
    (drop_sharedG hsh (by decide) (by decide) eu1)
    (drop_sharedG hsh (by decide) (by decide) era2)
    (drop_sharedG hsh (by decide) (by decide) eu2)
    (drop_sharedG hsh (by decide) (by decide) evi)
    (drop_sharedG hsh (by decide) (by decide) eai)

/-- Oracle-parametric twin of `Refine.Aggr.FixedEntry.result`. Authenticates the 144-byte
`B2M16` allowed-key identity blob via `FixedAllowed.entry_blob` (all 6 helper functions are
`v6IsOracle`-free and transferred via `obsFnG_of_sharedCalls`) and extracts the selected shape
controller (`shape < 19`) with `RepAddr64` pointers, `calls ⊆ cs`, and sub-log infix `slog <:+: log`. -/
theorem fixed_entry_observedGF {s : Source F} {G : ByteOracleFn}
    {ad od r : SourceValue F} {h t : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ok : FixedEntry.check s = true)
    (ob : ObsFnV6 s.world G "MultiStark::ix_aggr" [ad, od] h r t cs log) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      Canon (FixedAllowed.indexAt blob 64) ∧ Canon (FixedAllowed.indexAt blob 136) ∧
      ∃ (shape : Nat) (vAddr aAddr : SourceValue F) (m : Heap F) (calls : List (Call F))
        (slog : List V6Entry),
        shape < 19 ∧ calls ⊆ cs ∧ slog <:+: log ∧
        RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
        (⟨FixedEntry.name shape, FixedEntry.args shape vAddr aAddr blob od, m⟩ : Call F) ∈ cs ∧
        ObsFnV6 s.world G (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob od)
          m r t calls slog := by
  obtain ⟨hfn, hsh⟩ := Bool.and_eq_true_iff.mp ok
  have code := FixedDispatch.lookup_of_match hfn
  cases Refine.Aggr.FixedDispatchG.Paths.«MultiStark::ix_aggr».obsG code rfl ob
  all_goals
    rename_i m _ _ calls slog _ _ alen stream hash pack digest addr1 idx1 addr2 idx2 _ vi ai
      _ _ _ hintStream hintRead _ hintToField shape trace hlog
    subst alen
    obtain ⟨blob, size, pinned, vRep, aRep, vIdx, aIdx, cv, ca⟩ :=
      entry_blobG hsh stream hash pack addr1 idx1 addr2 idx2 vi ai
    have adEq := digest.symm.trans pinned
    have extHint := (obsFnG_v6_heap_extends hintStream).trans
      ((obsFnG_v6_heap_extends hintRead).trans (obsFnG_v6_heap_extends hintToField))
    have vRepM := vRep.mono extHint
    have aRepM := aRep.mono extHint
    try rw [vIdx, aIdx, adEq] at shape trace
    refine ⟨blob, size, adEq, cv, ca, ?_⟩
  case' n0 => refine ⟨0, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n1 => refine ⟨1, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n2 => refine ⟨2, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n3 => refine ⟨3, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n4 => refine ⟨4, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n5 => refine ⟨5, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n6 => refine ⟨6, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n7 => refine ⟨7, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n8 => refine ⟨8, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n9 => refine ⟨9, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n10 => refine ⟨10, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n11 => refine ⟨11, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n12 => refine ⟨12, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n13 => refine ⟨13, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n14 => refine ⟨14, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n15 => refine ⟨15, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n16 => refine ⟨16, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n17 => refine ⟨17, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  case' n18 => refine ⟨18, _, _, m, calls, slog, by decide, ?_, ?_, vRepM, aRepM, ?_, shape⟩
  all_goals
    first
    | (rw [hlog]; solve_log_infix)
    | (rw [trace]
       try intro c hc
       repeat first
         | exact List.mem_cons_self
         | exact List.mem_cons_of_mem _ hc
         | apply List.mem_cons_of_mem
         | apply List.mem_append_right)

/-! ## Section 7: Axiom Audits -/

/-- info: 'RefineG.FixedDispatch.verify_shards_fixed_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shards_fixed_refinesGF

/-- info: 'RefineG.FixedDispatch.verify_batch_fixed_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_fixed_refinesGF

/-- info: 'RefineG.FixedDispatch.verify_child_fixed_observedGF_of_callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_fixed_observedGF_of_callees

/-- info: 'RefineG.FixedDispatch.dispatch_recursiveG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch_recursiveG

/-- info: 'RefineG.FixedDispatch.dispatch_leafG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch_leafG

/-- info: 'RefineG.FixedDispatch.fixed_parent_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_parent_observedGF

/-- info: 'RefineG.FixedDispatch.fixed_entry_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_entry_observedGF

end RefineG.FixedDispatch

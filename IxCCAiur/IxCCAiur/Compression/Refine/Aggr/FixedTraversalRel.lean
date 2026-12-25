import IxCCAiur.Compression.Refine.Aggr.FixedPairRel
import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import Ix.Aggr.TreeOrder

/-! # Relation-preserving 19-shape fixed traversal and tree-order composition

Upgrades `Refine.Aggr.FixedTraversal` from `FixedRangeExecution.Observed` to
`FixedShapesSpec.Observed` across all 19 aggregation shapes (`0..18`):

* **Policy and per-node steps:** `StaticPolicyRel` pairs `FixedTraversal.StaticPolicy` with
  `FixedShapesSpec.check s = true` (with executable checker `checkStaticPolicyRel`).
  `NodeStepRel` pairs `BoundClaim` with `FixedShapesSpec.Observed` and projects to
  `FixedTraversal.NodeStep` via `FixedShapesSpec.observed_implies_rangeExecution` (`toNodeStep`).
* **Closure and rooted extraction (`extract_tree_rel`):** `TreeClosedRel` strengthens
  `FixedTraversal.TreeClosed` with the exact per-shape decoded claim-preimage relation from
  `FixedShapesSpec.ShapeSpec` across shapes `0–9`, `12` (collapsing shapes `10–11` via
  `FixedTraversal.rangeRoot_collapse`), `13–14` (`DischargeBindingRel`), `15`
  (`CrossBindingRel`), `16` (`CatalogJoinRel`), `17` (`DynamicLinkExtRel` and optional
  `BridgeCertRel`), and `18` (`DischargeEvalRel`, Mode 2 and Mode 3a). `extract_tree_rel`
  reuses `FixedTraversal.extract_tree` via `observed_implies_rangeExecution`, collects all
  Merkle and claim preimages (`FlatPairWitness.preimages`, `StructuralPairWitness.preimages`,
  canonical trees, node hashes, linked-entry preimages, and decoded claim bytes) into
  `sum.preimages` with proved `≤ 1024 * 2^64` byte-length bounds, embeds them into `sum.hashed`
  (so `FixedPairRel.no_address_collision_of_noCollision` covers the entire tree), and yields
  either a `Refine.Range.Collision sum.hashed` or a rooted `TreeRel od` with
  `TreeSummaryValidRel`.
* **Tree-order composition without global `WellFounded Dep`:** for `CheckEnv`-joinable trees
  (`IsCheckEnvJoinTree`, shapes `0–9`, `12`, `13–15`, `18`), builds `_root_.Aggr.JoinTree`,
  `_root_.Aggr.InorderDischarged`, and (on `IsCheckEnvAxTree`, shapes `0–9`, `12`, `13–15`, and
  Mode-3a `18`) `_root_.Aggr.InorderDischargedAx` over `AggregateSpec.canonicalAggrDecodersOn`
  under `¬ Collision sum.hashed` and `NoZeroMerkleOn sum.preimages`, yielding
  `fixedTraversal_cut_compose_of_joinTree`, `fixedTraversal_cut_compose_of_joinTree_closed`,
  and `fixedTraversal_cut_compose_ax_of_inorder`.
* **Full 19-shape derivation:** `TreeRel.toAggrDerivation19` constructs
  `_root_.Aggr.AggrDerivation19` across all 19 shapes (requiring `TreeRel.EvalPreimagesIn` for
  Shape 18 `evalAssumptions` trees, matching `AggregateSpec.StepEvalPreimagesIn`), followed by
  the deterministic leaf-acyclic soundness corollaries
  `fixedTraversal_aggrDerivation19_sound_deterministic` and
  `fixedTraversal_aggrDerivation19_linked_sound_deterministic` from `Ix.Aggr.TreeOrder`.

## Matching circuit loosenesses mirrored from `MultiStark::Aggregation`

`FixedShapesSpec` and `FixedBindingPrim` faithfully refine the deployed Aiur program
(`MultiStark/MultiStark/Modules/Aggregation.lean`) and `AggregatePure`, including four
unchecked edge cases that callers establishing downstream semantic hooks (`FixedLeafProps`)
must account for:

1. **`aggr_binding_class` and `aggr_binding_eq_addr`:** both read `_version` without checking
   its value and discard the remaining stream without asserting `Nil` (trailing bytes are
   unchecked; `aggr_binding_eq_addr` also leaves `count` unconstrained and stops at role `8`).
2. **`aggr_verify_eq_check_record`:** checks `safety = fbits[0] + 2 * fbits[1] = 1` and
   `kind = fbits[2] + 2 * fbits[3] ∈ {0, 2}`, leaving `flags` bits `4..7` unconstrained.
3. **`aggr_assert_codec_arity`:** enforces `(8, 8)` words for `codec = 1` and `(8, 0)` words
   for `codec = 2`, and accepts any `codec ∉ {1, 2}` without arity checks (Shape 18 Mode 3a
   separately enforces `codec = 1`).
4. **`aggr_verify_bridge_cert` (`tag = 228` disjunct):** for `tag = 228` (`Claim.check`),
   accepts `cert_claim_addr = cert_const ∨ checked_const = cert_const` (either the claim-byte
   digest or `pC.root` equals `cert_const`), whereas for `tag = 229` (`Claim.checkEnv`) it
   accepts only `cert_claim_addr = cert_const`.

Note: `Refine.Aggregation` and `Refine.Aggr.FixedBindingPrim` share four short declaration
names (`assert_structural_difference_refines`, `assert_structural_difference_refines'`,
`discharge_choice_refines`, `fold_path_refines`); neither namespace is opened unqualified here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Refine.Aggr.FixedTraversalRel

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI.P3.Wire (Key)
open Cryptix.CertiFRI.P3 (Digest)
open Ix.Cert.Aggr.Recursion (ByteNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open CompressWrapSpec (ValidBytes byteListToByteArray digestBytesEq_eq_one_iff)
open Refine.Range (Collision stmtDigest)
open Refine.Lenient (SampleBound)
open Refine.Aggr (keyDigest wordsV)
open Refine.Aggr.FixedAllowed (params)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.Aggr.FixedChildBridge
  (LeafChildGates RecursiveChildGates of_leaf of_recursive)
open Refine.Aggr.FixedTraversal
  (StaticPolicy checkStaticPolicy checkStaticPolicy_spec SlotClosed align_bytes
   RangeClosed rangeRoot_collapse TreeSummary TreeSummaryValid TreeClosed extract_tree)
open Refine.Aggregation
  (FlatPairWitness StructuralPairWitness ofL ofL_toL)
open Refine.Aggr.FixedPairRel
  (preimagesToByteLists preimagesToByteLists_mem preimagesToByteLists_mono
   preimagesToByteLists_append byteListToByteArray_ofBytes keyDigest_eq_packDigest
   NoZeroMerkleOn blake3BindingOn_of_noCollision canonicalTreePreimages_size
   canonicalTreePreimages_size_le linkedEntryPreimage_size sameContextBase_eq
   normOptTreeBytes normAxiomMergeBytes normLinkedMergeBytes
   checkOptionalTree_normOptTreeBytes assertAxiomsMerge_norm assertLinkedMerge_norm
   axiomMergePreimages axiomMergePreimages_size axiomsMerge_sound_of_preimages
   pairFlatRel_witness pairStructuralRel_witness)
open AggregateSpec
  (PreimagesIn optAddrSet optEvalSet optLinkedSet digestBytesToAddress
   digestBytesListMem ValidDigestList
   aggrCanonicalTreePreimages aggrTreeBytesLeaves aggrNodePreimage aggrLeafPreimage
   aggrLinkedEntryPreimage AggrTreeDecoders AggrTreeCommitments AggrTreeWireStmts
   Blake3BindingOn canonicalAggrDecodersOn canonicalAggrDecodersOn_commitments
   canonicalAggrDecodersOn_wireStmts checkEnvModeOf
   preimagesIn_refl preimagesIn_trans preimagesIn_append_left preimagesIn_append_right)

open private aggrParseCheckEnv_valid_len aggrParseCheck_valid_len aggrParseBinding_valid_len
  aggrParseCatalog_valid_len aggrParseDynamicLink_valid_len aggrParseEvalAssumed_valid_len
  aggrParseEvalDischargeOut_valid_len readU8_valid_len readDigest_valid_len readU64LE_valid_len
  from IxCCAiur.Compression.Refine.AggrTreePinned

open private aggrParseCheckEnv_ok_01 aggrParseCatalog_ok_01
  from IxCCAiur.Compression.AggregateSpec

/-! ## Section 1: Internal byte-length, list, and merge helpers -/

/-- Construct a `ByteArray` directly from a `List UInt8`. -/
def baOf (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

private theorem baOf_eq (bs : List UInt8) : byteListToByteArray (ofBytes bs) = baOf bs :=
  byteListToByteArray_ofBytes bs

private theorem baOf_size (bs : List UInt8) : (baOf bs).size = byteListLen (ofBytes bs) := by
  change bs.toArray.size = byteListLen (ofBytes bs)
  rw [List.size_toArray, WireBridge.byteListLen_ofBytes]

private theorem collision_mono {xs ys : List ByteList} (hsub : xs ⊆ ys)
    (hc : Collision xs) : Collision ys := by
  obtain ⟨a, ha, b, hb, hne, hh⟩ := hc
  exact ⟨a, hsub ha, b, hsub hb, hne, hh⟩

private theorem mem_append_sub {α : Type _} {a b : List α} :
    a ⊆ a ++ b ∧ b ⊆ a ++ b :=
  ⟨fun _ h => List.mem_append_left b h, fun _ h => List.mem_append_right a h⟩

private theorem checkEnv_len_le {bs : List UInt8}
    (h : (aggrParseCheckEnv (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseCheckEnv_valid_len h).2.1
  rw [baOf_size]; omega

private theorem check_len_le {bs : List UInt8}
    (h : (aggrParseCheck (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseCheck_valid_len h).2.1
  rw [baOf_size]; omega

private theorem binding_len_le {bs : List UInt8}
    (h : (aggrParseBinding (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseBinding_valid_len h).2.1
  rw [baOf_size]; omega

private theorem catalog_len_le {bs : List UInt8}
    (h : (aggrParseCatalog (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseCatalog_valid_len h).2.1
  rw [baOf_size]; omega

private theorem dynamicLink_len_le {bs : List UInt8}
    (h : (aggrParseDynamicLink (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseDynamicLink_valid_len h).2.1
  rw [baOf_size]; exact hl

private theorem evalAssumed_len_le {bs : List UInt8}
    (h : (aggrParseEvalAssumed (ofBytes bs)).ok = 1) : (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseEvalAssumed_valid_len h).2.1
  rw [baOf_size]; omega

private theorem evalDischargeOut_len_le {bs : List UInt8} {t c0 : Nat}
    (h : (aggrParseEvalDischargeOut (ofBytes bs) t c0).ok = 1) :
    (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hl := (aggrParseEvalDischargeOut_valid_len h).2.2.1
  rw [baOf_size]; omega

private theorem ite_elim_ok {α : Type _} (okFn : α → Nat) {bad th : α} {c : Bool}
    (hb : okFn bad = 0) (h : okFn (if c = true then bad else th) = 1) :
    c = false ∧ okFn th = 1 := by
  cases hc : c with
  | true => simp [hc, hb] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem readU8_len_of_ne_zero {s : ByteList} (h : (readU8 s).ok ≠ 0) :
    byteListLen s = byteListLen (readU8 s).rest + 1 := by
  have h1 : (readU8 s).ok = 1 := by
    cases s with
    | nil => exact (h rfl).elim
    | cons b r =>
      unfold readU8 at h ⊢
      by_cases hc : b < 256 <;> simp [hc] at h ⊢
  exact (readU8_valid_len h1).2

private theorem readDigest_len_of_ne_zero {s : ByteList} (h : ((readDigest s).ok == 0) = false) :
    byteListLen s = byteListLen (readDigest s).rest + 32 := by
  have h1 := (CompressWrapSpec.readDigest_ok_zero_or_one s).resolve_left
    (by simpa [beq_eq_false_iff_ne] using h)
  exact (readDigest_valid_len h1).2

private theorem readU64LE_len_of_ne_zero {s : ByteList} (h : ((readU64LE s).ok == 0) = false) :
    byteListLen s = byteListLen (readU64LE s).rest + 8 := by
  have h1 := (CompressWrapSpec.readU64LE_ok_zero_or_one s).resolve_left
    (by simpa [beq_eq_false_iff_ne] using h)
  exact (readU64LE_valid_len h1).2

private theorem evalAssumption_len_le {bs : List UInt8}
    (hok : (aggrParseEvalAssumption (ofBytes bs)).ok = 1) :
    (baOf bs).size ≤ 1024 * 2 ^ 64 := by
  have hlen : byteListLen (ofBytes bs) ≤ 140 := by
    generalize ofBytes bs = s at hok ⊢
    unfold aggrParseEvalAssumption at hok; dsimp only at hok
    obtain ⟨h0, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l0 := readU8_len_of_ne_zero (by simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0; exact h0.1)
    obtain ⟨h1, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l1 := readU8_len_of_ne_zero (by simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1; exact h1.1)
    obtain ⟨h2, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l2 := readDigest_len_of_ne_zero h2
    obtain ⟨h3, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l3 := readDigest_len_of_ne_zero h3
    obtain ⟨h4, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l4 := readDigest_len_of_ne_zero h4
    obtain ⟨h5, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
    have l5 := readU8_len_of_ne_zero (by simpa [beq_eq_false_iff_ne] using h5)
    split at hok
    · cases hr : (readU8 (readDigest (readDigest (readDigest (readU8 (readU8 s).rest).rest).rest).rest).rest).rest with
      | cons _ _ => rw [hr] at hok; cases hok
      | nil =>
        have hn : byteListLen .nil = 0 := rfl
        rw [hr, hn] at l5; omega
    · split at hok
      · obtain ⟨h6, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
        have l6 := readDigest_len_of_ne_zero h6
        obtain ⟨h7, hok⟩ := ite_elim_ok ParseEvalAssumptionOut.ok rfl hok
        have l7 := readU64LE_len_of_ne_zero h7
        cases hr : (readU64LE (readDigest (readU8 (readDigest (readDigest (readDigest (readU8 (readU8 s).rest).rest).rest).rest).rest).rest).rest).rest with
        | cons _ _ => rw [hr] at hok; cases hok
        | nil =>
          have hn : byteListLen .nil = 0 := rfl
          rw [hr, hn] at l7; omega
      · cases hok
  rw [baOf_size]; omega

private theorem validDigestBytes_mem {L : DigestBytesList} {d : DigestBytes}
    (hv : ValidDigestList L) (hm : digestBytesListMem d L) :
    CompressWrapSpec.ValidDigestBytes d := by
  induction L with
  | nil => simp [digestBytesListMem, AggregateSpec.digestBytesListToList] at hm
  | cons a rest ih =>
    simp only [digestBytesListMem, AggregateSpec.digestBytesListToList, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact hv.1
    · exact ih hv.2 hrest

private theorem checkPreimageDigest_eq_one_iff (expected : Digest32Words) (bs : ByteList) :
    checkPreimageDigest expected bs = 1 ↔ packDigest (blake3HashBytes bs) = expected :=
  AggregateSpec.digest32WordsEq_eq_one_iff _ _

private theorem optAddrEq_eq_one_iff (a b : OptAddr) : optAddrEq a b = 1 ↔ a = b := by
  cases a <;> cases b <;> simp [optAddrEq, digestBytesEq_eq_one_iff]

/-- Normalize the tree-byte argument of `aggrCatalogPart` to `[]` on the `tag = 229` branch
(where `treeBytes` is ignored). -/
def normCatalogPartBytes (pre tree : List UInt8) : List UInt8 :=
  if (readU8 (ofBytes pre)).val == 229 then [] else tree

private theorem catalogPart_norm {dg : Digest32Words} {pre tree : List UInt8}
    {L : DigestBytesList} (h : aggrCatalogPart dg (ofBytes pre) (ofBytes tree) = ⟨1, L, .nil⟩) :
    aggrCatalogPart dg (ofBytes pre) (ofBytes (normCatalogPartBytes pre tree)) = ⟨1, L, .nil⟩ := by
  unfold normCatalogPartBytes
  split
  · rename_i h229
    unfold aggrCatalogPart at h ⊢; dsimp only at h ⊢
    simp only [h229, ↓reduceIte] at h ⊢
    exact h
  · exact h

private theorem catalogPart_len_le {dg : Digest32Words} {pre tree : List UInt8}
    {L : DigestBytesList} (h : aggrCatalogPart dg (ofBytes pre) (ofBytes tree) = ⟨1, L, .nil⟩) :
    (baOf pre).size ≤ 1024 * 2 ^ 64 := by
  unfold aggrCatalogPart at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i hce0
          exact checkEnv_len_le
            ((aggrParseCheckEnv_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hce0))
      · split at h
        · cases h
        · rename_i hcat0
          exact catalog_len_le
            ((aggrParseCatalog_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hcat0))

/-! ## Section 2: Policy, per-node steps, and 19-shape closure -/

/-- `FixedTraversal.StaticPolicy` strengthened with `FixedShapesSpec.check s = true`. -/
structure StaticPolicyRel (s : Source F) (kb vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (rootA rootV : Digest) (idxA idxV : Nat) (blob : List UInt8)
    extends StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob where
  specCode : FixedShapesSpec.check s = true

/-- Extract `FixedRangeExecution.check s = true` from `FixedShapesSpec.check s = true`. -/
theorem rangeCheck_of_specCheck {s : Source F} (h : FixedShapesSpec.check s = true) :
    FixedRangeExecution.check s = true := by
  simp only [FixedShapesSpec.check, Bool.and_eq_true] at h
  exact h.1.1

/-- Executable checker for `StaticPolicyRel`. -/
def checkStaticPolicyRel (s : Source F) (kb vkA : ByteArray) (tbl : FlatIxvmTables)
    (idxA idxV : Nat) (blob : List UInt8) : Bool :=
  FixedShapesSpec.check s && checkStaticPolicy s kb vkA tbl idxA idxV blob

/-- Soundness of `checkStaticPolicyRel`. -/
theorem checkStaticPolicyRel_spec {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA idxV : Nat} {blob : List UInt8}
    (h : checkStaticPolicyRel s kb vkA tbl idxA idxV blob = true) :
    ∃ kA kV rootA rootV, StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob := by
  obtain ⟨hs, hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨kA, kV, rootA, rootV, P⟩ := checkStaticPolicy_spec hp
  exact ⟨kA, kV, rootA, rootV, P, hs⟩

/-- One observed execution of `MultiStark::ix_aggr` at byte node `n`, carrying the full
19-shape `FixedShapesSpec.Observed` specification alongside `BoundClaim`. -/
structure NodeStepRel (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables)
    (idxA : Nat) (n : ByteNode) where
  ad : Digest32Words
  od : Digest32Words
  r : SourceValue F
  t : Heap F
  cs : List (Call F)
  claim : BoundClaim idxA n ad od
  obs : FixedShapesSpec.Observed s kb tbl ad od r t cs

/-- Project a `NodeStepRel` down to `FixedTraversal.NodeStep` via
`FixedShapesSpec.observed_implies_rangeExecution`. -/
def NodeStepRel.toNodeStep {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {idxA : Nat} {n : ByteNode} (step : NodeStepRel s kb tbl idxA n) :
    FixedTraversal.NodeStep s kb tbl idxA n where
  ad := step.ad
  od := step.od
  r := step.r
  t := step.t
  cs := step.cs
  claim := step.claim
  obs := FixedShapesSpec.observed_implies_rangeExecution step.obs

/-- Construct a `NodeStepRel` from `FixedShapesSpec.check s = true`, a `FixedParent.Execution`,
and a 64-step sampling bound. -/
def NodeStepRel.ofExecution {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (code : FixedShapesSpec.check s = true)
    (claim : BoundClaim idxA n ad od)
    (run : FixedParent.Execution s kb tbl ad od h r t cs)
    (samples : SampleBound 64 cs) :
    NodeStepRel s kb tbl idxA n where
  ad := ad
  od := od
  r := r
  t := t
  cs := cs
  claim := claim
  obs := FixedShapesSpec.extract code run samples

/-- Replay-checked wrapper around `NodeStepRel.ofExecution`. -/
def NodeStepRel.ofReplay {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {idxA : Nat} {n : ByteNode} {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (code : FixedShapesSpec.check s = true)
    (claim : BoundClaim idxA n ad od)
    (run : FixedParent.Execution s kb tbl ad od h r t cs)
    (samples : FixedSamples.check cs = true) :
    NodeStepRel s kb tbl idxA n :=
  NodeStepRel.ofExecution code claim run (FixedSamples.bound samples)

/-- Partial map assigning at most one `NodeStepRel` to each aggregate byte node. -/
abbrev StepMapRel (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) (idxA : Nat) :=
  (n : ByteNode) → Option (NodeStepRel s kb tbl idxA n)

/-- Project a `StepMapRel` to `FixedTraversal.StepMap`. -/
def toStepMap {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables} {idxA : Nat}
    (read : StepMapRel s kb tbl idxA) : FixedTraversal.StepMap s kb tbl idxA :=
  fun n => (read n).map NodeStepRel.toNodeStep

/-- Construct `RangeClosed` on `toStepMap read` directly from a `NodeStepRel` observation. -/
theorem rangeClosedRel_of_obs {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA d : Nat} {blob : List UInt8} {read : StepMapRel s kb tbl idxA}
    {n : ByteNode} {od : Digest32Words} {step : NodeStepRel s kb tbl idxA n}
    (hread : read n = some step) (had : step.ad = keyDigest blob) (hod : step.od = od)
    (hchildren : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      (shape = 10 ∨ shape = 11) ∧
      (shape = 11 → ∀ j : Refine.Range.JoinNode,
        od = stmtDigest j.outBytes →
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.leftBytes) →
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest j.rightBytes) →
        (∀ nL : ByteNode,
          BoundClaim idxA nL (keyDigest blob) (stmtDigest j.leftBytes) →
          nL.1 = vkA → RangeClosed (vkA := vkA) (toStepMap read) blob d nL (stmtDigest j.leftBytes)) ∧
        (∀ nR : ByteNode,
          BoundClaim idxA nR (keyDigest blob) (stmtDigest j.rightBytes) →
          nR.1 = vkA → RangeClosed (vkA := vkA) (toStepMap read) blob d nR (stmtDigest j.rightBytes)))) :
    RangeClosed (vkA := vkA) (toStepMap read) blob (d + 1) n od :=
  FixedTraversal.rangeClosed_of_obs (vkA := vkA) (step := step.toNodeStep)
    (by simp [toStepMap, hread]) had hod (fun hlen hdig hlt hsub hfn heq =>
      hchildren hlen hdig hlt hsub hfn heq)

/-- Two closed child slots linked to an output preimage by a decoded preimage relation `Rel`. -/
def TwoSlotClosed (kb : ByteArray) (idxA : Nat) (vkA : ByteArray) (blob : List UInt8)
    (RecTarget : ByteNode → Digest32Words → Prop)
    (lb rb : Bool) (od : Digest32Words)
    (Rel : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∃ l r o : List UInt8, od = keyDigest o ∧
    SlotClosed kb idxA vkA blob RecTarget lb (keyDigest l) ∧
    SlotClosed kb idxA vkA blob RecTarget rb (keyDigest r) ∧
    Rel l r o

/-- Well-founded 19-shape traversal closure at depth `d` carrying the full `FixedShapesSpec`
relation at every visited node alongside the underlying `FixedTraversal.TreeClosed` closure. -/
def TreeClosedRel {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables} {idxA : Nat}
    (read : StepMapRel s kb tbl idxA) (vkA : ByteArray) (blob : List UInt8) :
    Nat → ByteNode → Digest32Words → Prop
  | 0, _, _ => False
  | d + 1, n, od =>
    let next := TreeClosedRel read vkA blob d
    TreeClosed (kb := kb) (toStepMap read) vkA blob (d + 1) n od ∧
    ∃ step, read n = some step ∧ step.ad = keyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (m : Heap F) (calls : List (Call F)),
      blob'.length = 80 ∧ keyDigest blob = keyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls ∧
      (blob' = blob →
        match shape with
        | 0 => SlotClosed kb idxA vkA blob next false od
        | 1 => SlotClosed kb idxA vkA blob next true od
        | 2 => TwoSlotClosed kb idxA vkA blob next false false od FixedShapesSpec.PairFlatRel
        | 3 => TwoSlotClosed kb idxA vkA blob next false true od FixedShapesSpec.PairFlatRel
        | 4 => TwoSlotClosed kb idxA vkA blob next true false od FixedShapesSpec.PairFlatRel
        | 5 => TwoSlotClosed kb idxA vkA blob next true true od FixedShapesSpec.PairFlatRel
        | 6 => TwoSlotClosed kb idxA vkA blob next false false od FixedShapesSpec.PairStructuralRel
        | 7 => TwoSlotClosed kb idxA vkA blob next false true od FixedShapesSpec.PairStructuralRel
        | 8 => TwoSlotClosed kb idxA vkA blob next true false od FixedShapesSpec.PairStructuralRel
        | 9 => TwoSlotClosed kb idxA vkA blob next true true od FixedShapesSpec.PairStructuralRel
        | 12 =>
          FixedRangeExecution.Result kb tbl (params blob) (keyDigest blob) od 12 ∧
          (∀ bs : ByteList,
            FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
            ∀ nSub : ByteNode,
              BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) →
              nSub.1 = vkA →
              RangeClosed (vkA := vkA) (toStepMap read) blob d nSub (stmtDigest bs))
        | 13 => TwoSlotClosed kb idxA vkA blob next false false od FixedBindingPrim.DischargeBindingRel
        | 14 => TwoSlotClosed kb idxA vkA blob next true false od FixedBindingPrim.DischargeBindingRel
        | 15 => TwoSlotClosed kb idxA vkA blob next true true od FixedBindingPrim.CrossBindingRel
        | 16 => TwoSlotClosed kb idxA vkA blob next true true od FixedBindingPrim.CatalogJoinRel
        | 17 =>
          ∃ (o : List UInt8) (vkBytes claimBytes : ByteArray),
            od = keyDigest o ∧ FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
            let pDL := aggrParseDynamicLink (ofBytes o)
            match pDL.bridge with
            | .noBridge => True
            | .someBridge spec binding _ codec certConst =>
              aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
              ∃ (kind : Bool) (l : List UInt8),
                SlotClosed kb idxA vkA blob next kind (keyDigest l) ∧
                FixedBindingPrim.BridgeCertRel spec binding certConst l
        | 18 =>
          ∃ (lb rb : Bool),
            TwoSlotClosed kb idxA vkA blob next lb rb od (FixedBindingPrim.DischargeEvalRel rb)
        | _ => False)

/-- Project `TreeClosedRel` to `FixedTraversal.TreeClosed` on `toStepMap read`. -/
theorem treeClosedRel_toTreeClosed {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA d : Nat} {blob : List UInt8} {read : StepMapRel s kb tbl idxA}
    {n : ByteNode} {od : Digest32Words}
    (h : TreeClosedRel read vkA blob d n od) :
    TreeClosed (kb := kb) (toStepMap read) vkA blob d n od := by
  cases d with
  | zero => exact h
  | succ _ => exact h.1

/-- Construct `TreeClosedRel` at depth `d + 1` directly from an observed `NodeStepRel` whenever
no bare interior range shape (`10` or `11`) is selected and every recovered recursive child
closes at depth `d`. -/
theorem treeClosedRel_of_obs {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA d : Nat} {blob : List UInt8} {read : StepMapRel s kb tbl idxA}
    {n : ByteNode} {od : Digest32Words} {step : NodeStepRel s kb tbl idxA n}
    (hread : read n = some step) (had : step.ad = keyDigest blob) (hod : step.od = od)
    (hnotRange : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 10 ∧ shape ≠ 11)
    (hrecWhole : ∀ {blob' : List UInt8} {shape : Nat} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 12 →
      ∀ {cd : Digest32Words} {c : ByteNode},
        FixedParent.Child kb (params blob) (keyDigest blob) true cd →
        BoundClaim idxA c (keyDigest blob) cd → c.1 = vkA →
        TreeClosedRel read vkA blob d c cd)
    (hrecRange : ∀ {blob' : List UInt8} {m : Heap F} {calls : List (Call F)},
      blob'.length = 80 → keyDigest blob = keyDigest blob' →
      calls ⊆ step.cs →
      ObsFn s.world (FixedEntry.name 12) (FixedEntry.args 12 blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      ∀ {bs : ByteList} {nSub : ByteNode},
        FixedParent.Child kb (params blob) (keyDigest blob) true (stmtDigest bs) →
        BoundClaim idxA nSub (keyDigest blob) (stmtDigest bs) → nSub.1 = vkA →
        RangeClosed (vkA := vkA) (toStepMap read) blob d nSub (stmtDigest bs)) :
    TreeClosedRel read vkA blob (d + 1) n od := by
  refine ⟨FixedTraversal.treeClosed_of_obs (vkA := vkA) (step := step.toNodeStep)
    (by simp [toStepMap, hread]) had hod
    (fun {_ _ _ _} hlen hdig hlt hsub hfn heq => hnotRange hlen hdig hlt hsub hfn heq)
    (fun {_ _ _ _} hlen hdig hlt hsub hfn heq hne {_ _} hc hcl hk =>
      treeClosedRel_toTreeClosed (hrecWhole hlen hdig hlt hsub hfn heq hne hc hcl hk))
    (fun {_ _ _} hlen hdig hsub hfn heq {_ _} hc hcl hk =>
      hrecRange hlen hdig hsub hfn heq hc hcl hk), ?_⟩
  have hobs := step.obs
  rw [had, hod] at hobs
  obtain ⟨blob', hlen, hdig, -, -, shape, m, calls, hlt, hsub, -, hfn, -, hspec⟩ := hobs
  refine ⟨step, hread, had, hod, blob', shape, m, calls, hlen, hdig, hlt, hsub, hfn, ?_⟩
  intro heq
  subst blob'
  have hnr := hnotRange hlen hdig hlt hsub hfn rfl
  have mkSlot : ∀ (hne12 : shape ≠ 12) (recB : Bool) (cd : Digest32Words),
      FixedParent.Child kb (params blob) (keyDigest blob) recB cd →
      SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) recB cd := by
    intro hne12 recB cd hc
    refine ⟨hc, fun hr c hcl hk => ?_⟩
    subst hr
    exact hrecWhole hlen hdig hlt hsub hfn rfl hne12 hc hcl hk
  have mkTwo : ∀ (hne12 : shape ≠ 12) {lb rb : Bool} {Rel},
      FixedShapesSpec.TwoChildSpec kb (params blob) (keyDigest blob) od lb rb Rel →
      TwoSlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb rb od Rel := by
    rintro hne12 lb rb Rel ⟨l, r, o, ho, hl, hr, hrel⟩
    exact ⟨l, r, o, ho, mkSlot hne12 lb _ hl, mkSlot hne12 rb _ hr, hrel⟩
  interval_cases shape
  · exact mkSlot (by decide) false od hspec
  · exact mkSlot (by decide) true od hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact (hnr.1 rfl).elim
  · exact (hnr.2 rfl).elim
  · exact ⟨hspec, fun bs hc nSub hcl hk => hrecRange hlen hdig hsub hfn rfl hc hcl hk⟩
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · obtain ⟨o, vkB, cb, ho, hext, hbr⟩ := hspec
    refine ⟨o, vkB, cb, ho, hext, ?_⟩
    dsimp only at hbr ⊢
    generalize (aggrParseDynamicLink (ofBytes o)).bridge = br at hbr ⊢
    cases br with
    | noBridge => trivial
    | someBridge _ _ _ _ _ =>
      obtain ⟨har, kind, l, hch, hbrel⟩ := hbr
      exact ⟨har, kind, l, mkSlot (by decide) kind _ hch, hbrel⟩
  · obtain ⟨lb, rb, htwo⟩ := hspec
    exact ⟨lb, rb, mkTwo (by decide) htwo⟩

/-! ## Section 3: Negative controls on `TreeClosedRel` -/

theorem not_treeClosedRel_zero {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables} {idxA : Nat}
    (read : StepMapRel s kb tbl idxA) (vkA : ByteArray) (blob : List UInt8)
    (n : ByteNode) (od : Digest32Words) :
    ¬ TreeClosedRel read vkA blob 0 n od :=
  fun h => h

theorem not_treeClosedRel_missing {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {idxA d : Nat} {blob : List UInt8} {read : StepMapRel s kb tbl idxA}
    {n : ByteNode} {od : Digest32Words} (hnone : read n = none) :
    ¬ TreeClosedRel read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ _ =>
    rintro ⟨_, step, hsome, _⟩
    rw [hnone] at hsome; cases hsome

theorem not_treeClosedRel_digest_mismatch {s : Source F} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {idxA d : Nat} {blob : List UInt8}
    {read : StepMapRel s kb tbl idxA} {n : ByteNode} {od : Digest32Words}
    {step : NodeStepRel s kb tbl idxA n}
    (hsome : read n = some step) (hne : step.od ≠ od) :
    ¬ TreeClosedRel read vkA blob d n od := by
  cases d with
  | zero => exact fun h => h
  | succ _ =>
    rintro ⟨_, step', hsome', -, hod, _⟩
    cases Option.some.inj (hsome.symm.trans hsome')
    exact hne hod

/-! ## Section 4: Inductive 19-shape witness tree, preimages, and `extract_tree_rel` -/

/-- Linked-entry preimages (210-byte `0xE8 0x0F` entry plus 33-byte Merkle leaf preimage) hashed
during a Shape 18 Mode 3a step. -/
def linkedEntryPreimagesFor (r leafBytes : List UInt8) : List ByteArray :=
  let pDL := aggrParseDynamicLink (ofBytes r)
  let pLeaf := aggrParseEvalAssumption (ofBytes leafBytes)
  match pDL.bridge with
  | .noBridge => []
  | .someBridge dlSpec dlBind tgtConst codec certConst =>
    [aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
       pLeaf.typ dlSpec dlBind,
     aggrLeafPreimage (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
       pLeaf.typ dlSpec dlBind)]

/-- Explicit inductive witness tree recovered from a collision-free traversal across all 19
aggregation shapes (with Shapes `10–11` assembled into `rangeRoot`). -/
inductive TreeRel : Digest32Words → Type where
  | ixvmLeaf (od : Digest32Words) (node : ByteNode) : TreeRel od
  | rangeRoot (od : Digest32Words) (node : ByteNode) : TreeRel od
  | wrap (recB : Bool) {od : Digest32Words} (sub : TreeRel od) : TreeRel od
  | pairFlat (lb rb : Bool) (l r o : List UInt8) (w : FlatPairWitness)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | pairStructural (lb rb : Bool) (l r o : List UInt8) (w : StructuralPairWitness)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | dischargeBinding (lb : Bool) (l r o : List UInt8)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | crossBinding (l r o bL bR tl tr to_ : List UInt8)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | catalogJoin (l r o tbL tbR tbO : List UInt8) (L R O : DigestBytesList)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | dynamicLinkNoBridge (o : List UInt8) (vkBytes claimBytes : ByteArray) : TreeRel (keyDigest o)
  | dynamicLinkBridge (o : List UInt8) (vkBytes claimBytes : ByteArray)
      (kind : Bool) (bBytes : List UInt8) (tB : TreeRel (keyDigest bBytes)) :
      TreeRel (keyDigest o)
  | dischargeEvalMode2 (lb rb : Bool)
      (l r o tb0 tbOut leafBytes bb recBytes tl tr to_ : List UInt8)
      (E0 EOut : DigestBytesList)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)
  | dischargeEvalMode3a (lb : Bool)
      (l r o tb0 tbOut leafBytes pl ol : List UInt8)
      (E0 EOut : DigestBytesList)
      (tL : TreeRel (keyDigest l)) (tR : TreeRel (keyDigest r)) : TreeRel (keyDigest o)

/-- All reached IxVM leaves (including assembled Shape 12 range roots) in left-to-right order. -/
def TreeRel.leaves : ∀ {od : Digest32Words}, TreeRel od → List (Digest32Words × ByteNode)
  | _, .ixvmLeaf od node => [(od, node)]
  | _, .rangeRoot od node => [(od, node)]
  | _, .wrap _ sub => sub.leaves
  | _, .pairFlat _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .pairStructural _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .dischargeBinding _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .dynamicLinkNoBridge _ _ _ => []
  | _, .dynamicLinkBridge _ _ _ _ _ tB => tB.leaves
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR => tL.leaves ++ tR.leaves

/-- Left-to-right `CheckEnv`-branch leaves (omitting binding-leaf and eval-discharger-leaf
auxiliary right children so every leaf contributes to the root's `CheckEnv` subjects). -/
def TreeRel.checkEnvLeaves : ∀ {od : Digest32Words}, TreeRel od → List (Digest32Words × ByteNode)
  | _, .ixvmLeaf od node => [(od, node)]
  | _, .rangeRoot od node => [(od, node)]
  | _, .wrap _ sub => sub.checkEnvLeaves
  | _, .pairFlat _ _ _ _ _ _ tL tR => tL.checkEnvLeaves ++ tR.checkEnvLeaves
  | _, .pairStructural _ _ _ _ _ _ tL tR => tL.checkEnvLeaves ++ tR.checkEnvLeaves
  | _, .dischargeBinding _ _ _ _ tL _ => tL.checkEnvLeaves
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => tL.checkEnvLeaves ++ tR.checkEnvLeaves
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => []
  | _, .dynamicLinkNoBridge _ _ _ => []
  | _, .dynamicLinkBridge _ _ _ _ _ _ => []
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _ => tL.checkEnvLeaves
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => tL.checkEnvLeaves

theorem TreeRel.checkEnvLeaves_subset_leaves : ∀ {od : Digest32Words} (t : TreeRel od),
    t.checkEnvLeaves ⊆ t.leaves
  | _, .ixvmLeaf _ _ => List.Subset.refl _
  | _, .rangeRoot _ _ => List.Subset.refl _
  | _, .wrap _ sub => sub.checkEnvLeaves_subset_leaves
  | _, .pairFlat _ _ _ _ _ _ tL tR =>
    List.append_subset.mpr
      ⟨fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx),
       fun _ hx => List.mem_append_right _ (tR.checkEnvLeaves_subset_leaves hx)⟩
  | _, .pairStructural _ _ _ _ _ _ tL tR =>
    List.append_subset.mpr
      ⟨fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx),
       fun _ hx => List.mem_append_right _ (tR.checkEnvLeaves_subset_leaves hx)⟩
  | _, .dischargeBinding _ _ _ _ tL _ =>
    fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx)
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR =>
    List.append_subset.mpr
      ⟨fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx),
       fun _ hx => List.mem_append_right _ (tR.checkEnvLeaves_subset_leaves hx)⟩
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => List.nil_subset _
  | _, .dynamicLinkNoBridge _ _ _ => List.nil_subset _
  | _, .dynamicLinkBridge _ _ _ _ _ _ => List.nil_subset _
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _ =>
    fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx)
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ =>
    fun _ hx => List.mem_append_left _ (tL.checkEnvLeaves_subset_leaves hx)

/-- Finite `ByteArray` preimage table covering all bounded-length claim preimages and Merkle
node/leaf/linked-entry preimages checked across `t`. Every entry has size `≤ 1024 * 2^64`
whenever `TreeRelValid` holds (`TreeRel.preimages_size_le`). -/
def TreeRel.preimages : ∀ {od : Digest32Words}, TreeRel od → List ByteArray
  | _, .ixvmLeaf _ _ => []
  | _, .rangeRoot _ _ => []
  | _, .wrap _ sub => sub.preimages
  | _, .pairFlat _ _ l r o w tL tR =>
    [baOf l, baOf r, baOf o] ++ w.preimages ++ tL.preimages ++ tR.preimages
  | _, .pairStructural _ _ l r o w tL tR =>
    [baOf l, baOf r, baOf o] ++
      w.preimages (aggrParseCheckEnv (ofBytes l)) (aggrParseCheckEnv (ofBytes r)) ++
      tL.preimages ++ tR.preimages
  | _, .dischargeBinding _ l r o tL tR =>
    [baOf l, baOf r, baOf o] ++ tL.preimages ++ tR.preimages
  | _, .crossBinding l r o _ _ tl tr to_ tL tR =>
    [baOf l, baOf r, baOf o,
      aggrNodePreimage (aggrParseCheckEnv (ofBytes l)).root
        (aggrParseCheckEnv (ofBytes r)).root] ++
      axiomMergePreimages tl tr to_ ++ tL.preimages ++ tR.preimages
  | _, .catalogJoin l r o tbL tbR tbO _ _ _ tL tR =>
    [baOf l, baOf r, baOf o] ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbL)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbR)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbO)) ++
      tL.preimages ++ tR.preimages
  | _, .dynamicLinkNoBridge o _ _ => [baOf o]
  | _, .dynamicLinkBridge o _ _ _ bBytes tB => [baOf o, baOf bBytes] ++ tB.preimages
  | _, .dischargeEvalMode2 _ _ l r o tb0 tbOut leafBytes _ _ tl tr to_ _ _ tL tR =>
    [baOf l, baOf r, baOf o, baOf leafBytes] ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tb0)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbOut)) ++
      axiomMergePreimages tl tr to_ ++ tL.preimages ++ tR.preimages
  | _, .dischargeEvalMode3a _ l r o tb0 tbOut leafBytes pl ol _ _ tL tR =>
    [baOf l, baOf r, baOf o, baOf leafBytes] ++
      linkedEntryPreimagesFor r leafBytes ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tb0)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbOut)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes pl)) ++
      aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes ol)) ++
      tL.preimages ++ tR.preimages

/-- Additional `ByteList` preimages hashed by `FixedBindingPrim` helpers whose lengths are not
re-retained inside the decoded `FixedShapesSpec` predicates (binding sections in Shapes 15 and
18 Mode 2, `@Eq` constant records, and external Shape 17 verifying keys). -/
def TreeRel.extraHashed : ∀ {od : Digest32Words}, TreeRel od → List ByteList
  | _, .ixvmLeaf _ _ => []
  | _, .rangeRoot _ _ => []
  | _, .wrap _ sub => sub.extraHashed
  | _, .pairFlat _ _ _ _ _ _ tL tR => tL.extraHashed ++ tR.extraHashed
  | _, .pairStructural _ _ _ _ _ _ tL tR => tL.extraHashed ++ tR.extraHashed
  | _, .dischargeBinding _ _ _ _ tL tR => tL.extraHashed ++ tR.extraHashed
  | _, .crossBinding _ _ _ bL bR _ _ _ tL tR =>
    [ofBytes bL, ofBytes bR] ++ tL.extraHashed ++ tR.extraHashed
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR => tL.extraHashed ++ tR.extraHashed
  | _, .dynamicLinkNoBridge _ vkBytes claimBytes =>
    [ofBytes vkBytes.data.toList, ofBytes claimBytes.data.toList]
  | _, .dynamicLinkBridge _ vkBytes claimBytes _ _ tB =>
    [ofBytes vkBytes.data.toList, ofBytes claimBytes.data.toList] ++ tB.extraHashed
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ bb recBytes _ _ _ _ _ tL tR =>
    [ofBytes bb, ofBytes recBytes] ++ tL.extraHashed ++ tR.extraHashed
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR => tL.extraHashed ++ tR.extraHashed

/-- Local syntactic and `FixedShapesSpec` validity invariant for every node of `TreeRel`. -/
def TreeRelValid (kb : ByteArray) (ixvmTbl : FlatIxvmTables) (ap : AllowedParams)
    (ad : Digest32Words) : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf od _ => FixedParent.Child kb ap ad false od
  | _, .rangeRoot od _ => FixedRangeExecution.Result kb ixvmTbl ap ad od 12
  | _, .wrap _ sub => TreeRelValid kb ixvmTbl ap ad sub
  | _, .pairFlat _ _ l r o w tL tR =>
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧ w.Valid pL pR pO ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .pairStructural _ _ l r o w tL tR =>
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧ w.Valid pL pR pO ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dischargeBinding _ l r o tL tR =>
    FixedBindingPrim.DischargeBindingRel l r o ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .crossBinding l r o bL bR tl tr to_ tL tR =>
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    let clsL := aggrContextClass pL.ctx (ofBytes bL)
    let clsR := aggrContextClass pR.ctx (ofBytes bR)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
    (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
    clsL.ok = 1 ∧ clsR.ok = 1 ∧ clsL.cls = clsR.cls ∧
    pL.ctx.spec = pO.ctx.spec ∧ pR.ctx.spec = pO.ctx.spec ∧
    pO.ctx.binding = clsL.cls ∧ pO.ctx.validator = 5 ∧
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1 ∧
    pL.root ≠ pR.root ∧ pO.root = aggrNodeHash pL.root pR.root ∧
    pL.assumptions = .none ∧ pR.assumptions = .none ∧ pO.assumptions = .none ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .catalogJoin l r o tbL tbR tbO L R O tL tR =>
    (aggrParseCatalog (ofBytes o)).ok = 1 ∧
    aggrCatalogPart (keyDigest l) (ofBytes l) (ofBytes tbL) = ⟨1, L, .nil⟩ ∧
    aggrCatalogPart (keyDigest r) (ofBytes r) (ofBytes tbR) = ⟨1, R, .nil⟩ ∧
    aggrCheckCanonicalTree (aggrParseCatalog (ofBytes o)).members (ofBytes tbO) = ⟨1, O, .nil⟩ ∧
    aggrAssertUnion L R O = 1 ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dynamicLinkNoBridge o vkBytes claimBytes =>
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
    (aggrParseDynamicLink (ofBytes o)).bridge = .noBridge
  | _, .dynamicLinkBridge o vkBytes claimBytes kind bBytes tB =>
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
    FixedParent.Child kb ap ad kind (keyDigest bBytes) ∧
    (∃ spec binding tgt codec certConst,
      let pDL := aggrParseDynamicLink (ofBytes o)
      pDL.bridge = .someBridge spec binding tgt codec certConst ∧
      aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
      FixedBindingPrim.BridgeCertRel spec binding certConst bBytes) ∧
    TreeRelValid kb ixvmTbl ap ad tB
  | _, .dischargeEvalMode2 _ _ l r o tb0 tbOut leafBytes bb recBytes tl tr to_ E0 EOut tL tR =>
    let p0 := aggrParseEvalAssumed (ofBytes l)
    let pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
    let rem := aggrExtractRemovedLeaf E0 EOut
    let pLeaf := aggrParseEvalAssumption (ofBytes leafBytes)
    let pC1 := aggrParseCheck (ofBytes r)
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
    p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
    aggrCheckCanonicalTree p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
    aggrCheckOptionalTree pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
    rem.ok = 1 ∧
    checkPreimageDigest (packAddress rem.removed) (ofBytes leafBytes) = 1 ∧
    pLeaf.ok = 1 ∧
    p0.linked = .none ∧ pOut.linkedOpt = .none ∧
    pC1.ok = 1 ∧ pC1.ctx.validator = 3 ∧
    p0.ctx.spec = pC1.ctx.spec ∧ p0.ctx.binding = pC1.ctx.binding ∧
    pC1.assumptions = .none ∧
    aggrVerifyEqCheckRecord pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs pLeaf.typ
      (ofBytes bb) (ofBytes recBytes) = 1 ∧
    aggrAssertAxiomsMerge p0.ctx.axioms pC1.ctx.axioms pOut.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1 ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dischargeEvalMode3a _ l r o tb0 tbOut leafBytes pl ol E0 EOut tL tR =>
    let p0 := aggrParseEvalAssumed (ofBytes l)
    let pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
    let rem := aggrExtractRemovedLeaf E0 EOut
    let pLeaf := aggrParseEvalAssumption (ofBytes leafBytes)
    let pDL := aggrParseDynamicLink (ofBytes r)
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
    p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
    aggrCheckCanonicalTree p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
    aggrCheckOptionalTree pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
    rem.ok = 1 ∧
    checkPreimageDigest (packAddress rem.removed) (ofBytes leafBytes) = 1 ∧
    pLeaf.ok = 1 ∧ pDL.ok = 1 ∧
    (∃ leafVk dlSpec dlBind tgtConst certConst leafEntry codec,
      pLeaf.circuit = .someCircuitRef leafVk leafEntry ∧
      pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst ∧
      pDL.vkDigest = leafVk ∧ pDL.entryIdx = leafEntry ∧
      dlSpec = p0.ctx.spec ∧ dlBind = p0.ctx.binding ∧
      codec = u64BytesOfU32 1 ∧
      aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1 ∧
      aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1 ∧
      aggrAssertLinkedMerge p0.linked
        (.some (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
          pLeaf.typ dlSpec dlBind))
        pOut.linkedOpt (ofBytes pl) (ofBytes ol) = 1 ∧
      p0.ctx.axioms = pOut.ctx.axioms) ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR

private theorem linkedEntryPreimagesFor_size_le (r leafBytes : List UInt8) {ba : ByteArray}
    (h : ba ∈ linkedEntryPreimagesFor r leafBytes) : ba.size ≤ 1024 * 2 ^ 64 := by
  unfold linkedEntryPreimagesFor at h
  dsimp only at h
  generalize (aggrParseDynamicLink (ofBytes r)).bridge = br at h
  cases br with
  | noBridge => cases h
  | someBridge _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [linkedEntryPreimage_size]; omega
    · rw [Refine.Aggregation.aggrLeafPreimage_size]; omega

/-- Every byte array in `t.preimages` satisfies the BLAKE3 length bound `≤ 1024 * 2^64`. -/
theorem TreeRel.preimages_size_le {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} :
    ∀ {od : Digest32Words} {t : TreeRel od},
      TreeRelValid kb ixvmTbl ap ad t →
      ∀ ba ∈ t.preimages, ba.size ≤ 1024 * 2 ^ 64
  | _, .ixvmLeaf _ _, _, _, h => by cases h
  | _, .rangeRoot _ _, _, _, h => by cases h
  | _, .wrap _ sub, hv, ba, h => sub.preimages_size_le hv ba h
  | _, .pairFlat _ _ l r o w tL tR, hv, ba, h => by
    obtain ⟨okL, okR, okO, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | rfl | rfl) | hw) | hL) | hR
    · exact checkEnv_len_le okL
    · exact checkEnv_len_le okR
    · exact checkEnv_len_le okO
    · rcases w.preimages_size hw with hs | hs <;> omega
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .pairStructural _ _ l r o w tL tR, hv, ba, h => by
    obtain ⟨okL, okR, okO, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | rfl | rfl) | hw) | hL) | hR
    · exact checkEnv_len_le okL
    · exact checkEnv_len_le okR
    · exact checkEnv_len_le okO
    · rcases w.preimages_size _ _ hw with hs | hs <;> omega
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .dischargeBinding _ l r o tL tR, hv, ba, h => by
    obtain ⟨⟨okL, _, okR, _, _, okO, _⟩, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl | rfl) | hL) | hR
    · exact checkEnv_len_le okL
    · exact binding_len_le okR
    · exact checkEnv_len_le okO
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .crossBinding l r o _ _ _ _ _ tL tR, hv, ba, h => by
    obtain ⟨okL, okR, okO, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | rfl | rfl | rfl) | hax) | hL) | hR
    · exact checkEnv_len_le okL
    · exact checkEnv_len_le okR
    · exact checkEnv_len_le okO
    · rw [Refine.Aggregation.aggrNodePreimage_size]; omega
    · rcases axiomMergePreimages_size hax with hs | hs <;> omega
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .catalogJoin l r o _ _ _ _ _ _ tL tR, hv, ba, h => by
    obtain ⟨okO, hpL, hpR, _, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((((rfl | rfl | rfl) | htL) | htR) | htO) | hL) | hR
    · exact catalogPart_len_le hpL
    · exact catalogPart_len_le hpR
    · exact catalog_len_le okO
    · exact canonicalTreePreimages_size_le _ htL
    · exact canonicalTreePreimages_size_le _ htR
    · exact canonicalTreePreimages_size_le _ htO
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .dynamicLinkNoBridge o _ _, hv, ba, h => by
    simp only [TreeRel.preimages, List.mem_singleton] at h
    subst h
    exact dynamicLink_len_le hv.1.2.2.2.2.2.1
  | _, .dynamicLinkBridge o _ _ _ bBytes tB, hv, ba, h => by
    obtain ⟨hext, _, ⟨_, _, _, _, _, _, _, hbr⟩, hvB⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | hB
    · exact dynamicLink_len_le hext.2.2.2.2.2.1
    · rcases hbr with hc | hce
      · exact check_len_le hc.1
      · exact checkEnv_len_le hce.1
    · exact tB.preimages_size_le hvB ba hB
  | _, .dischargeEvalMode2 _ _ l r o _ _ leafBytes _ _ _ _ _ _ _ tL tR, hv, ba, h => by
    obtain ⟨ok0, okO, _, _, _, _, _, _, _, _, okLeaf, _, _, okC1, _, _, _, _, _, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((((rfl | rfl | rfl | rfl) | h0) | hO) | hax) | hL) | hR
    · exact evalAssumed_len_le ok0
    · exact check_len_le okC1
    · exact evalDischargeOut_len_le okO
    · exact evalAssumption_len_le okLeaf
    · exact canonicalTreePreimages_size_le _ h0
    · exact canonicalTreePreimages_size_le _ hO
    · rcases axiomMergePreimages_size hax with hs | hs <;> omega
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR
  | _, .dischargeEvalMode3a _ l r o _ _ leafBytes _ _ _ _ tL tR, hv, ba, h => by
    obtain ⟨ok0, okO, _, _, _, _, _, _, _, _, okLeaf, okDL, _, hvL, hvR⟩ := hv
    simp only [TreeRel.preimages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((((((rfl | rfl | rfl | rfl) | hle) | h0) | hO) | hpl) | hol) | hL) | hR
    · exact evalAssumed_len_le ok0
    · exact dynamicLink_len_le okDL
    · exact evalDischargeOut_len_le okO
    · exact evalAssumption_len_le okLeaf
    · exact linkedEntryPreimagesFor_size_le r leafBytes hle
    · exact canonicalTreePreimages_size_le _ h0
    · exact canonicalTreePreimages_size_le _ hO
    · exact canonicalTreePreimages_size_le _ hpl
    · exact canonicalTreePreimages_size_le _ hol
    · exact tL.preimages_size_le hvL ba hL
    · exact tR.preimages_size_le hvR ba hR

/-- Summary collected by `extract_tree_rel`, bundling the underlying `FixedTraversal.TreeSummary`
together with the accumulated `ByteArray` preimage table `preimages`, full collision-tracked
`hashed` byte lists, leaves, recursive children, Shape 17 dynamic-link digests, and traces. -/
structure TreeSummaryRel (s : Source F) where
  base : TreeSummary s
  hashed : List ByteList
  preimages : List ByteArray
  leaves : List (Digest32Words × ByteNode)
  recNodes : List ByteNode
  dynamicLinks : List Digest32Words
  traces : List (List (Call F))

/-- Validity of a `TreeSummaryRel` under `StaticPolicy`: the base summary is valid, every leaf
passes `LeafChildGates`, every recursive child passes `RecursiveChildGates`, every Shape 17
digest satisfies `FixedShapesSpec.DynamicLinkSpec`, every preimage in `sum.preimages` is mapped
into `sum.hashed` and has size `≤ 1024 * 2^64`, and `sum.base.hashed ⊆ sum.hashed`. -/
structure TreeSummaryValidRel (s : Source F) (kb vkA : ByteArray) (kA kV : Key)
    (idxA idxV : Nat) (blob : List UInt8) (sum : TreeSummaryRel s) : Prop where
  baseValid : TreeSummaryValid s kb vkA kA kV idxA idxV blob sum.base
  leavesValid : ∀ lf ∈ sum.leaves, LeafChildGates kA kV idxV kb lf.1 lf.2
  recNodesValid : ∀ rn ∈ sum.recNodes,
    ∃ od', RecursiveChildGates kA kV idxA vkA (keyDigest blob) od' rn
  dynamicLinksValid : ∀ ex ∈ sum.dynamicLinks,
    FixedShapesSpec.DynamicLinkSpec kb (params blob) (keyDigest blob) ex
  preimagesInHashed : preimagesToByteLists sum.preimages ⊆ sum.hashed
  preimagesSize : ∀ ba ∈ sum.preimages, ba.size ≤ 1024 * 2 ^ 64
  baseHashedSub : sum.base.hashed ⊆ sum.hashed

/-- A `TreeSummaryValidRel` yields `Blake3BindingOn sum.preimages` directly from absence of a
`Refine.Range.Collision sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem TreeSummaryValidRel.blake3BindingOn {s : Source F} {kb vkA : ByteArray} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s}
    (hv : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    Blake3BindingOn sum.preimages :=
  blake3BindingOn_of_noCollision hv.preimagesInHashed nc hv.preimagesSize hnoZero

private def RawOk (kb vkA : ByteArray) (ixvmTbl : FlatIxvmTables) (kA kV : Key)
    (idxA idxV : Nat) (blob : List UInt8) (od : Digest32Words)
    (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode))
    (recNodes : List ByteNode) (dynLinks : List Digest32Words) : Prop :=
  ∃ t : TreeRel od,
    TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t ∧
    t.leaves = leaves ∧
    (∀ lf ∈ leaves, LeafChildGates kA kV idxV kb lf.1 lf.2) ∧
    (∀ rn ∈ recNodes, ∃ od', RecursiveChildGates kA kV idxA vkA (keyDigest blob) od' rn) ∧
    (∀ ex ∈ dynLinks, FixedShapesSpec.DynamicLinkSpec kb (params blob) (keyDigest blob) ex) ∧
    preimagesToByteLists t.preimages ⊆ hashed ∧
    t.extraHashed ⊆ hashed

private theorem extract_slot_rel {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV d : Nat} {blob : List UInt8}
    {read : StepMapRel s kb ixvmTbl idxA} {recB : Bool} {cd : Digest32Words}
    (P : StaticPolicy s kb vkA ixvmTbl kA kV rootA rootV idxA idxV blob)
    (ih : ∀ {n' od'}, TreeClosedRel read vkA blob d n' od' →
      ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
        (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
        (∃ st, read n' = some st ∧ st.cs ∈ traces) ∧
        (Collision hashed ∨
          RawOk kb vkA ixvmTbl kA kV idxA idxV blob od' hashed leaves recNodes dynLinks))
    (hslot : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) recB cd) :
    ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (Collision hashed ∨
        RawOk kb vkA ixvmTbl kA kV idxA idxV blob cd hashed leaves recNodes dynLinks) := by
  obtain ⟨hchild, hrec⟩ := hslot
  cases recB with
  | false =>
    obtain ⟨_, leafNode, hgates⟩ := of_leaf P.pins P.decV P.rootV_eq P.idxV_eq hchild
    exact ⟨[], [(cd, leafNode)], [], [], [], (fun _ h => by cases h),
      .inr ⟨.ixvmLeaf cd leafNode, hchild, rfl,
        (fun lf h => by cases List.mem_singleton.mp h; exact hgates),
        (fun _ h => by cases h), (fun _ h => by cases h),
        List.nil_subset _, List.nil_subset _⟩⟩
  | true =>
    obtain ⟨cNode, _, hclaim, hbr⟩ :=
      of_recursive P.pins P.decA P.rootA_eq P.pinA P.idxA_eq P.vkASize P.chkA hchild
    rcases hbr with hcol | hgates
    · exact ⟨[ofBytes cNode.1.data.toList, ofBytes vkA.data.toList], [], [], [], [],
        (fun _ h => by cases h), .inl hcol⟩
    · obtain ⟨hashed, leaves, recNodes, dynLinks, traces, htr, _, hres⟩ :=
        ih (hrec rfl cNode hclaim hgates.1)
      refine ⟨hashed, leaves, cNode :: recNodes, dynLinks, traces, htr, ?_⟩
      rcases hres with hcol | ⟨t, htv, htl, hlf, hrn, hdl, hp, he⟩
      · exact .inl hcol
      · refine .inr ⟨t, htv, htl, hlf, fun rn h => ?_, hdl, hp, he⟩
        rcases List.mem_cons.mp h with rfl | hr
        · exact ⟨cd, hgates⟩
        · exact hrn rn hr

private theorem raw_binary {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV d : Nat} {blob : List UInt8}
    {read : StepMapRel s kb ixvmTbl idxA} {n : ByteNode} {step : NodeStepRel s kb ixvmTbl idxA n}
    {lb rb : Bool} {cdL cdR od : Digest32Words}
    (P : StaticPolicy s kb vkA ixvmTbl kA kV rootA rootV idxA idxV blob)
    (hread : read n = some step)
    (ih : ∀ {n' od'}, TreeClosedRel read vkA blob d n' od' →
      ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
        (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
        (∃ st, read n' = some st ∧ st.cs ∈ traces) ∧
        (Collision hashed ∨
          RawOk kb vkA ixvmTbl kA kV idxA idxV blob od' hashed leaves recNodes dynLinks))
    (hsL : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb cdL)
    (hsR : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) rb cdR)
    (build : ∀ (tL : TreeRel cdL) (tR : TreeRel cdR),
      TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) tL →
      TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) tR →
      ∃ t : TreeRel od,
        TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t ∧
        t.leaves = tL.leaves ++ tR.leaves) :
    ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (∃ st, read n = some st ∧ st.cs ∈ traces) ∧
      (Collision hashed ∨
        RawOk kb vkA ixvmTbl kA kV idxA idxV blob od hashed leaves recNodes dynLinks) := by
  obtain ⟨hL, lL, rL, dL, trL, htrL, resL⟩ := extract_slot_rel P ih hsL
  obtain ⟨hR, lR, rR, dR, trR, htrR, resR⟩ := extract_slot_rel P ih hsR
  have htrAll : ∀ cs ∈ step.cs :: (trL ++ trR), ∃ m st, read m = some st ∧ st.cs = cs := by
    intro cs hcs
    rcases List.mem_cons.mp hcs with rfl | hr
    · exact ⟨n, step, hread, rfl⟩
    · exact (List.mem_append.mp hr).elim (htrL cs) (htrR cs)
  have hroot : ∃ st, read n = some st ∧ st.cs ∈ step.cs :: (trL ++ trR) :=
    ⟨step, hread, List.mem_cons_self⟩
  rcases resL with hcL | ⟨tL, hvL, hlL, hlfL, hrnL, hdlL, _, _⟩
  · exact ⟨hL ++ hR, lL ++ lR, rL ++ rR, dL ++ dR, step.cs :: (trL ++ trR),
      htrAll, hroot, .inl (collision_mono mem_append_sub.1 hcL)⟩
  rcases resR with hcR | ⟨tR, hvR, hlR, hlfR, hrnR, hdlR, _, _⟩
  · exact ⟨hL ++ hR, lL ++ lR, rL ++ rR, dL ++ dR, step.cs :: (trL ++ trR),
      htrAll, hroot, .inl (collision_mono mem_append_sub.2 hcR)⟩
  obtain ⟨t, hvt, htl⟩ := build tL tR hvL hvR
  refine ⟨hL ++ hR ++ preimagesToByteLists t.preimages ++ t.extraHashed,
    lL ++ lR, rL ++ rR, dL ++ dR, step.cs :: (trL ++ trR), htrAll, hroot,
    .inr ⟨t, hvt, by rw [htl, hlL, hlR],
      fun lf h => (List.mem_append.mp h).elim (hlfL lf) (hlfR lf),
      fun rn h => (List.mem_append.mp h).elim (hrnL rn) (hrnR rn),
      fun ex h => (List.mem_append.mp h).elim (hdlL ex) (hdlR ex),
      fun x hx => List.mem_append_left _ (List.mem_append_right _ hx),
      fun x hx => List.mem_append_right _ hx⟩⟩

private theorem extract_tree_rel_aux {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV d : Nat} {blob : List UInt8}
    {read : StepMapRel s kb ixvmTbl idxA} {n : ByteNode} {od : Digest32Words}
    (P : StaticPolicy s kb vkA ixvmTbl kA kV rootA rootV idxA idxV blob)
    (hclosed : TreeClosedRel read vkA blob d n od) :
    ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (∃ st, read n = some st ∧ st.cs ∈ traces) ∧
      (Collision hashed ∨
        RawOk kb vkA ixvmTbl kA kV idxA idxV blob od hashed leaves recNodes dynLinks) := by
  induction d generalizing n od with
  | zero => exact False.elim hclosed
  | succ d ih =>
    obtain ⟨_, step, hread, -, -, blob', shape, m, calls, -, hdig, hlt, -, -, hbranch⟩ := hclosed
    rcases align_bytes hdig with hcol | heq
    · exact ⟨[ofBytes blob, ofBytes blob'], [], [], [], [step.cs],
        (fun cs h => by cases List.mem_singleton.mp h; exact ⟨n, step, hread, rfl⟩),
        ⟨step, hread, List.mem_cons_self⟩, .inl hcol⟩
    · subst blob'
      have hb := hbranch rfl
      let G : Prop :=
        ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode))
          (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
          (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
          (∃ st, read n = some st ∧ st.cs ∈ traces) ∧
          (Collision hashed ∨
            RawOk kb vkA ixvmTbl kA kV idxA idxV blob od hashed leaves recNodes dynLinks)
      have handleWrap : ∀ (recB : Bool),
          SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) recB od → G := by
        intro recB hslot
        obtain ⟨h0, l0, r0, d0, tr0, htr0, res0⟩ := extract_slot_rel P ih hslot
        refine ⟨h0, l0, r0, d0, step.cs :: tr0,
          (fun cs h => (List.mem_cons.mp h).elim (fun e => ⟨n, step, hread, e.symm⟩) (htr0 cs)),
          ⟨step, hread, List.mem_cons_self⟩, ?_⟩
        rcases res0 with hc | ⟨t, htv, htl, hlf, hrn, hdl, hp, he⟩
        · exact .inl hc
        · exact .inr ⟨.wrap recB t, htv, htl, hlf, hrn, hdl, hp, he⟩
      have handleFlat : ∀ (lb rb : Bool),
          TwoSlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb rb od
            FixedShapesSpec.PairFlatRel → G := by
        rintro lb rb ⟨l, r, o, rfl, hsL, hsR, hrel⟩
        obtain ⟨okL, okR, okO, w, hw⟩ := pairFlatRel_witness hrel
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.pairFlat lb rb l r o w tL tR, ⟨okL, okR, okO, hw, hvL, hvR⟩, rfl⟩
      have handleStruct : ∀ (lb rb : Bool),
          TwoSlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb rb od
            FixedShapesSpec.PairStructuralRel → G := by
        rintro lb rb ⟨l, r, o, rfl, hsL, hsR, hrel⟩
        obtain ⟨okL, okR, okO, w, hw⟩ := pairStructuralRel_witness hrel
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.pairStructural lb rb l r o w tL tR, ⟨okL, okR, okO, hw, hvL, hvR⟩, rfl⟩
      have handleDisch : ∀ (lb : Bool),
          TwoSlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb false od
            FixedBindingPrim.DischargeBindingRel → G := by
        rintro lb ⟨l, r, o, rfl, hsL, hsR, hrel⟩
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.dischargeBinding lb l r o tL tR, ⟨hrel, hvL, hvR⟩, rfl⟩
      interval_cases shape
      · exact handleWrap false hb
      · exact handleWrap true hb
      · exact handleFlat false false hb
      · exact handleFlat false true hb
      · exact handleFlat true false hb
      · exact handleFlat true true hb
      · exact handleStruct false false hb
      · exact handleStruct false true hb
      · exact handleStruct true false hb
      · exact handleStruct true true hb
      · exact False.elim hb
      · exact False.elim hb
      · obtain ⟨hroot, hsub⟩ := hb
        obtain ⟨hashed, recs, trs, htr, hres⟩ := rangeRoot_collapse P hroot hsub
        have htr' : ∀ cs ∈ step.cs :: trs, ∃ m st, read m = some st ∧ st.cs = cs := by
          intro cs h
          rcases List.mem_cons.mp h with rfl | hr
          · exact ⟨n, step, hread, rfl⟩
          · obtain ⟨m', st', hm', hcs'⟩ := htr cs hr
            simp only [toStepMap, Option.map_eq_some_iff] at hm'
            obtain ⟨st0, hst0, rfl⟩ := hm'
            exact ⟨m', st0, hst0, hcs'⟩
        rcases hres with hcol | ⟨⟨leafNode, hleaf⟩, hrecs⟩
        · exact ⟨hashed, [], recs, [], step.cs :: trs, htr',
            ⟨step, hread, List.mem_cons_self⟩, .inl hcol⟩
        · exact ⟨hashed, [(od, leafNode)], recs, [], step.cs :: trs, htr',
            ⟨step, hread, List.mem_cons_self⟩,
            .inr ⟨.rangeRoot od leafNode, hroot, rfl,
              (fun lf h => by cases List.mem_singleton.mp h; exact hleaf),
              hrecs, (fun _ h => by cases h),
              List.nil_subset _, List.nil_subset _⟩⟩
      · exact handleDisch false hb
      · exact handleDisch true hb
      · obtain ⟨l, r, o, rfl, hsL, hsR, okL, okR, okO, vL, vR, bL, bR,
          cL, cR, cEq, sL, sR, bEq, vO, ⟨tl, tr, to_, hax⟩, rNe, rO, aL, aR, aO⟩ := hb
        set nAx := normAxiomMergeBytes (aggrParseCheckEnv (ofBytes l)).ctx.axioms
          (aggrParseCheckEnv (ofBytes r)).ctx.axioms tl tr to_
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.crossBinding l r o bL bR nAx.1 nAx.2.1 nAx.2.2 tL tR,
            ⟨okL, okR, okO, vL, vR, cL, cR, cEq, sL, sR, bEq, vO,
              assertAxiomsMerge_norm hax, rNe, rO, aL, aR, aO, hvL, hvR⟩, rfl⟩
      · obtain ⟨l, r, o, rfl, hsL, hsR, okO, tbL, tbR, tbO, L, R, O, hpL, hpR, htO, hu⟩ := hb
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.catalogJoin l r o (normCatalogPartBytes l tbL) (normCatalogPartBytes r tbR)
              tbO L R O tL tR,
            ⟨okO, catalogPart_norm hpL, catalogPart_norm hpR, htO, hu, hvL, hvR⟩, rfl⟩
      · obtain ⟨o, vkB, cb, rfl, hext, hbr⟩ := hb
        dsimp only at hbr
        cases hbrEq : (aggrParseDynamicLink (ofBytes o)).bridge with
        | noBridge =>
          have hspec : FixedShapesSpec.DynamicLinkSpec kb (params blob) (keyDigest blob) (keyDigest o) :=
            ⟨o, vkB, cb, rfl, hext, by simp [hbrEq]⟩
          refine ⟨preimagesToByteLists [baOf o] ++ [ofBytes vkB.data.toList, ofBytes cb.data.toList],
            [], [], [keyDigest o], [step.cs],
            (fun cs h => by cases List.mem_singleton.mp h; exact ⟨n, step, hread, rfl⟩),
            ⟨step, hread, List.mem_cons_self⟩,
            .inr ⟨.dynamicLinkNoBridge o vkB cb, ⟨hext, hbrEq⟩, rfl,
              (fun _ h => by cases h), (fun _ h => by cases h),
              (fun ex h => by cases List.mem_singleton.mp h; exact hspec),
              mem_append_sub.1, mem_append_sub.2⟩⟩
        | someBridge spec binding tgt codec certConst =>
          rw [hbrEq] at hbr
          obtain ⟨har, kind, bBytes, hslot, hbrel⟩ := hbr
          have hspec : FixedShapesSpec.DynamicLinkSpec kb (params blob) (keyDigest blob) (keyDigest o) :=
            ⟨o, vkB, cb, rfl, hext, by
              simp only [hbrEq]
              exact ⟨har, kind, bBytes, hslot.1, hbrel⟩⟩
          obtain ⟨h0, l0, r0, d0, tr0, htr0, res0⟩ := extract_slot_rel P ih hslot
          have htrAll : ∀ cs ∈ step.cs :: tr0, ∃ m st, read m = some st ∧ st.cs = cs :=
            fun cs h => (List.mem_cons.mp h).elim (fun e => ⟨n, step, hread, e.symm⟩) (htr0 cs)
          have hroot : ∃ st, read n = some st ∧ st.cs ∈ step.cs :: tr0 :=
            ⟨step, hread, List.mem_cons_self⟩
          rcases res0 with hc | ⟨tB, hvB, hlB, hlfB, hrnB, hdlB, _, _⟩
          · exact ⟨h0, l0, r0, keyDigest o :: d0, step.cs :: tr0, htrAll, hroot, .inl hc⟩
          · let t : TreeRel (keyDigest o) := .dynamicLinkBridge o vkB cb kind bBytes tB
            refine ⟨h0 ++ preimagesToByteLists t.preimages ++ t.extraHashed,
              l0, r0, keyDigest o :: d0, step.cs :: tr0, htrAll, hroot,
              .inr ⟨t, ⟨hext, hslot.1, ⟨spec, binding, tgt, codec, certConst, hbrEq, har, hbrel⟩, hvB⟩,
                hlB, hlfB, hrnB,
                (fun ex h => (List.mem_cons.mp h).elim (fun e => e ▸ hspec) (hdlB ex)),
                fun x hx => List.mem_append_left _ (List.mem_append_right _ hx),
                fun x hx => List.mem_append_right _ hx⟩⟩
      · obtain ⟨lb, rb, l, r, o, rfl, hsL, hsR,
          ok0, okO, eSp, eBn, eTgt, eAsm, tb0, tbOut, leafBytes, E0, EOut,
          h0, hO, hrem, hpre, okLeaf, hmode⟩ := hb
        set p0 := aggrParseEvalAssumed (ofBytes l)
        set pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
        rcases hmode with hm2 | hm3
        · obtain ⟨hl0, hlO, okC1, vC1, sC1, bC1, aC1, ⟨bb, recB, heqRec⟩, ⟨tl, tr, to_, hax⟩⟩ := hm2
          set nAx := normAxiomMergeBytes p0.ctx.axioms (aggrParseCheck (ofBytes r)).ctx.axioms tl tr to_
          exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
            ⟨.dischargeEvalMode2 lb rb l r o tb0 (normOptTreeBytes pOut.evalOpt tbOut) leafBytes
                bb recB nAx.1 nAx.2.1 nAx.2.2 E0 EOut tL tR,
              ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, checkOptionalTree_normOptTreeBytes hO,
                hrem, hpre, okLeaf, hl0, hlO, okC1, vC1, sC1, bC1, aC1, heqRec,
                assertAxiomsMerge_norm hax, hvL, hvR⟩, rfl⟩
        · obtain ⟨rfl, okDL, leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
            hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout, ⟨pl, ol, hlm⟩, haxEq⟩ := hm3
          set pDL := aggrParseDynamicLink (ofBytes r)
          set pLeaf := aggrParseEvalAssumption (ofBytes leafBytes)
          set eAddr := aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
            pLeaf.typ dlSpec dlBind
          set nLm := normLinkedMergeBytes p0.linked eAddr pl ol
          exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
            ⟨.dischargeEvalMode3a lb l r o tb0 (normOptTreeBytes pOut.evalOpt tbOut) leafBytes
                nLm.1 nLm.2 E0 EOut tL tR,
              ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, checkOptionalTree_normOptTreeBytes hO,
                hrem, hpre, okLeaf, okDL,
                ⟨leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
                  hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout,
                  assertLinkedMerge_norm hlm, haxEq⟩, hvL, hvR⟩, rfl⟩

/-- **Main 19-shape relation-preserving rooted extraction.**
From `StaticPolicyRel` (carrying `FixedShapesSpec.check s = true`) and a depth-bounded
`TreeClosedRel` witness at `(n, od)`, recovers a `TreeSummaryRel` whose traces all originate in
`read` and include the root's trace, reusing `FixedTraversal.extract_tree` via
`observed_implies_rangeExecution`. Either there is an explicit `Refine.Range.Collision sum.hashed`
covering all base, range, Merkle, and claim preimages of the tree, or `TreeSummaryValidRel` holds
together with a rooted `TreeRel od` satisfying `TreeRelValid` with `t.preimages = sum.preimages`
and `t.leaves = sum.leaves`. -/
theorem extract_tree_rel {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {rootA rootV : Digest} {idxA idxV d : Nat} {blob : List UInt8}
    {read : StepMapRel s kb ixvmTbl idxA} {n : ByteNode} {od : Digest32Words}
    (P : StaticPolicyRel s kb vkA ixvmTbl kA kV rootA rootV idxA idxV blob)
    (hclosed : TreeClosedRel read vkA blob d n od) :
    ∃ sum : TreeSummaryRel s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ st, read n = some st ∧ st.cs ∈ sum.traces) ∧
      (Collision sum.hashed ∨
        (TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum ∧
          ∃ t : TreeRel od,
            TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t ∧
            t.preimages = sum.preimages ∧
            t.leaves = sum.leaves)) := by
  obtain ⟨base, hbaseTr, hbaseRes⟩ :=
    extract_tree P.toStaticPolicy (treeClosedRel_toTreeClosed hclosed)
  obtain ⟨hashed, leaves, recNodes, dynLinks, traces, htr, hrootTr, hres⟩ :=
    extract_tree_rel_aux P.toStaticPolicy hclosed
  have hbaseTr' : ∀ cs ∈ base.traces, ∃ m st, read m = some st ∧ st.cs = cs := by
    intro cs hcs
    obtain ⟨m, st, hm, he⟩ := hbaseTr cs hcs
    simp only [toStepMap, Option.map_eq_some_iff] at hm
    obtain ⟨st0, hst0, rfl⟩ := hm
    exact ⟨m, st0, hst0, he⟩
  have htrAll : ∀ cs ∈ base.traces ++ traces, ∃ m st, read m = some st ∧ st.cs = cs :=
    fun cs h => (List.mem_append.mp h).elim (hbaseTr' cs) (htr cs)
  have hrootAll : ∃ st, read n = some st ∧ st.cs ∈ base.traces ++ traces :=
    let ⟨st, hst, hm⟩ := hrootTr
    ⟨st, hst, List.mem_append_right _ hm⟩
  rcases hbaseRes with hcBase | hvBase
  · exact ⟨⟨base, base.hashed ++ hashed, [], leaves, recNodes, dynLinks, base.traces ++ traces⟩,
      htrAll, hrootAll, .inl (collision_mono mem_append_sub.1 hcBase)⟩
  rcases hres with hcRel | ⟨t, hvt, htl, hlf, hrn, hdl, hpreSub, _⟩
  · exact ⟨⟨base, base.hashed ++ hashed, [], leaves, recNodes, dynLinks, base.traces ++ traces⟩,
      htrAll, hrootAll, .inl (collision_mono mem_append_sub.2 hcRel)⟩
  refine ⟨⟨base, base.hashed ++ hashed, t.preimages, leaves, recNodes, dynLinks,
      base.traces ++ traces⟩,
    htrAll, hrootAll, .inr ⟨?_, t, hvt, rfl, htl⟩⟩
  exact
    { baseValid := hvBase
      leavesValid := hlf
      recNodesValid := hrn
      dynamicLinksValid := hdl
      preimagesInHashed := fun x hx => List.mem_append_right _ (hpreSub hx)
      preimagesSize := t.preimages_size_le hvt
      baseHashedSub := mem_append_sub.1 }

/-! ## Section 5: Per-shape semantic corollaries (Shapes 2–9, 13–16, 18) -/

theorem TreeRelValid.pairFlat_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {lb rb : Bool} {l r o : List UInt8}
    {w : FlatPairWitness} {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.pairFlat lb rb l r o w tL tR)) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 :=
  FixedShapesSpec.pairFlatRel_refuses_10_11
    (FixedPairRel.pairFlatRel_of_witness hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)

theorem TreeRelValid.pairStructural_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {lb rb : Bool} {l r o : List UInt8}
    {w : StructuralPairWitness} {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.pairStructural lb rb l r o w tL tR)) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 :=
  FixedShapesSpec.pairStructuralRel_refuses_10_11
    (FixedPairRel.pairStructuralRel_of_witness hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)

theorem TreeRelValid.dischargeBinding_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {lb : Bool} {l r o : List UInt8}
    {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.dischargeBinding lb l r o tL tR)) :
    (aggrParseCheckEnv (ofBytes l)).ctx.validator = 4 ∧
    (aggrParseCheckEnv (ofBytes o)).ctx.validator = 3 ∧
    (aggrParseCheckEnv (ofBytes l)).ctx.validator ≠ 10 ∧
    (aggrParseCheckEnv (ofBytes l)).ctx.validator ≠ 11 :=
  FixedShapesSpec.dischargeBindingRel_refuses_10_11 hv.1

theorem TreeRelValid.crossBinding_validators {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {l r o bL bR tl tr to_ : List UInt8}
    {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.crossBinding l r o bL bR tl tr to_ tL tR)) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
    (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
    pL.ctx.validator ≠ 4 ∧ pR.ctx.validator ≠ 4 ∧
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator = 5 := by
  obtain ⟨okL, okR, okO, vL, vR, cL, cR, cEq, sL, sR, bEq, vO, hax, rNe, rO, aL, aR, aO, _, _⟩ := hv
  exact FixedShapesSpec.crossBindingRel_validators
    ⟨okL, okR, okO, vL, vR, bL, bR, cL, cR, cEq, sL, sR, bEq, vO, ⟨tl, tr, to_, hax⟩,
      rNe, rO, aL, aR, aO⟩

theorem TreeRelValid.catalogJoin_member_iff {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {l r o tbL tbR tbO : List UInt8}
    {L R O : DigestBytesList} {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.catalogJoin l r o tbL tbR tbO L R O tL tR)) :
    ∀ x, digestBytesListMem x O ↔ digestBytesListMem x L ∨ digestBytesListMem x R := by
  obtain ⟨okO, hpL, hpR, htO, hu, _, _⟩ := hv
  have hval : ∀ {dg pre tb M}, aggrCatalogPart dg pre tb = ⟨1, M, .nil⟩ → ValidDigestList M := by
    intro dg pre tb M hp
    unfold aggrCatalogPart at hp; dsimp only at hp
    split at hp
    · cases hp
    · split at hp
      · cases hp
      · split at hp
        · repeat (first | (split at hp; · cases hp) | (cases hp; exact ⟨CompressWrapSpec.validDigestBytes_digest32ToDigestBytes _, trivial⟩))
        · split at hp
          · cases hp
          · have hok : (aggrCheckCanonicalTree (aggrParseCatalog pre).members tb).ok = 1 := by rw [hp]
            have hs := AggregateSpec.aggrCheckCanonicalTree_sound _ _ hok
            rw [hp] at hs; exact hs.2.1
  exact AggregateSpec.aggrAssertUnion_sound (hval hpL) (hval hpR) hu

theorem TreeRelValid.dischargeEvalMode2_rel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {lb rb : Bool}
    {l r o tb0 tbOut leafBytes bb recBytes tl tr to_ : List UInt8}
    {E0 EOut : DigestBytesList} {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad
      (.dischargeEvalMode2 lb rb l r o tb0 tbOut leafBytes bb recBytes tl tr to_ E0 EOut tL tR)) :
    FixedBindingPrim.DischargeEvalRel rb l r o := by
  obtain ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, hO, hrem, hpre, okLeaf,
    hl0, hlO, okC1, vC1, sC1, bC1, aC1, heqRec, hax, _, _⟩ := hv
  exact ⟨ok0, okO, eSp, eBn, eTgt, eAsm, tb0, tbOut, leafBytes, E0, EOut,
    h0, hO, hrem, hpre, okLeaf, .inl ⟨hl0, hlO, okC1, vC1, sC1, bC1, aC1,
      ⟨bb, recBytes, heqRec⟩, ⟨tl, tr, to_, hax⟩⟩⟩

theorem TreeRelValid.dischargeEvalMode3a_rel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {lb : Bool}
    {l r o tb0 tbOut leafBytes pl ol : List UInt8}
    {E0 EOut : DigestBytesList} {tL : TreeRel (keyDigest l)} {tR : TreeRel (keyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad
      (.dischargeEvalMode3a lb l r o tb0 tbOut leafBytes pl ol E0 EOut tL tR)) :
    FixedBindingPrim.DischargeEvalRel true l r o := by
  obtain ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, hO, hrem, hpre, okLeaf, okDL,
    ⟨leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
      hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout, hlm, haxEq⟩, _, _⟩ := hv
  exact ⟨ok0, okO, eSp, eBn, eTgt, eAsm, tb0, tbOut, leafBytes, E0, EOut,
    h0, hO, hrem, hpre, okLeaf, .inr ⟨rfl, okDL, leafVk, dlSpec, dlBind, tgtConst, certConst,
      leafEntry, codec, hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout,
      ⟨pl, ol, hlm⟩, haxEq⟩⟩

/-! ## Section 6: `JoinTree`, `InorderDischarged`, `InorderDischargedAx`, and cut composition -/

/-- Subject address set extracted from a decoded `AggrNodeStmt`. -/
def stmtSubjects (dec : AggrTreeDecoders) (od : Digest32Words) : _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ S _ _ _ _ => S
  | _ => fun _ => False

/-- Typing-assumption address set extracted from a decoded `AggrNodeStmt`. -/
def stmtAssumptions (dec : AggrTreeDecoders) (od : Digest32Words) : _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ _ A _ _ _ => A
  | _ => fun _ => False

/-- User-axiom address set extracted from a decoded `AggrNodeStmt`. -/
def stmtAxioms (dec : AggrTreeDecoders) (od : Digest32Words) : _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ _ _ Ax _ _ => Ax
  | _ => fun _ => False

/-- Trees whose `CheckEnv` spine uses only shapes `0–9`, `12`, `13–15`, and `18` (preserving or
joining `(S, A)` sets without entering `Catalog` or `DynamicLink` roots). -/
def IsCheckEnvJoinTree : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf _ _ => True
  | _, .rangeRoot _ _ => True
  | _, .wrap _ sub => IsCheckEnvJoinTree sub
  | _, .pairFlat _ _ _ _ _ _ tL tR => IsCheckEnvJoinTree tL ∧ IsCheckEnvJoinTree tR
  | _, .pairStructural _ _ _ _ _ _ tL tR => IsCheckEnvJoinTree tL ∧ IsCheckEnvJoinTree tR
  | _, .dischargeBinding _ _ _ _ tL _ => IsCheckEnvJoinTree tL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => IsCheckEnvJoinTree tL ∧ IsCheckEnvJoinTree tR
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => False
  | _, .dynamicLinkNoBridge _ _ _ => False
  | _, .dynamicLinkBridge _ _ _ _ _ _ => False
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _ => IsCheckEnvJoinTree tL
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => IsCheckEnvJoinTree tL

/-- `CheckEnv` trees whose root axiom set is the exact union of `t.checkEnvLeaves`'s axiom sets
(shapes `0–9`, `12`, `13–15`, and Mode-3a `18`; Mode-2 `18` merges axioms from an auxiliary
`@Eq` `Claim.check` leaf and is handled in `AggrDerivation19` below). -/
def IsCheckEnvAxTree : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf _ _ => True
  | _, .rangeRoot _ _ => True
  | _, .wrap _ sub => IsCheckEnvAxTree sub
  | _, .pairFlat _ _ _ _ _ _ tL tR => IsCheckEnvAxTree tL ∧ IsCheckEnvAxTree tR
  | _, .pairStructural _ _ _ _ _ _ tL tR => IsCheckEnvAxTree tL ∧ IsCheckEnvAxTree tR
  | _, .dischargeBinding _ _ _ _ tL _ => IsCheckEnvAxTree tL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => IsCheckEnvAxTree tL ∧ IsCheckEnvAxTree tR
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => False
  | _, .dynamicLinkNoBridge _ _ _ => False
  | _, .dynamicLinkBridge _ _ _ _ _ _ => False
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => IsCheckEnvAxTree tL

theorem IsCheckEnvAxTree.toJoinTreePred : ∀ {od : Digest32Words} {t : TreeRel od},
    IsCheckEnvAxTree t → IsCheckEnvJoinTree t
  | _, .ixvmLeaf _ _, h => h
  | _, .rangeRoot _ _, h => h
  | _, .wrap _ sub, h => IsCheckEnvAxTree.toJoinTreePred (t := sub) h
  | _, .pairFlat _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toJoinTreePred (t := tL) h.1, IsCheckEnvAxTree.toJoinTreePred (t := tR) h.2⟩
  | _, .pairStructural _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toJoinTreePred (t := tL) h.1, IsCheckEnvAxTree.toJoinTreePred (t := tR) h.2⟩
  | _, .dischargeBinding _ _ _ _ tL _, hL => IsCheckEnvAxTree.toJoinTreePred (t := tL) hL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toJoinTreePred (t := tL) h.1, IsCheckEnvAxTree.toJoinTreePred (t := tR) h.2⟩
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, h => h
  | _, .dynamicLinkNoBridge _ _ _, h => h
  | _, .dynamicLinkBridge _ _ _ _ _ _, h => h
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h => False.elim h
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _, hL =>
    IsCheckEnvAxTree.toJoinTreePred (t := tL) hL

private theorem stmt_checkEnv_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (stmts : AggrTreeWireStmts preTbl dec) {bs : List UInt8}
    (hok : (aggrParseCheckEnv (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := aggrParseCheckEnv (ofBytes bs)
    stmtSubjects dec (keyDigest bs) = dec.addrSet p.root ∧
    stmtAssumptions dec (keyDigest bs) = optAddrSet dec.addrSet p.assumptions ∧
    stmtAxioms dec (keyDigest bs) = optAddrSet dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_checkEnv hok (by rwa [baOf_eq])
  rw [← keyDigest_eq_packDigest] at hs
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_evalAssumed_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (stmts : AggrTreeWireStmts preTbl dec) {bs : List UInt8}
    (hok : (aggrParseEvalAssumed (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := aggrParseEvalAssumed (ofBytes bs)
    stmtSubjects dec (keyDigest bs) = dec.evalTargetSet p.tag p.target ∧
    stmtAssumptions dec (keyDigest bs) = optAddrSet dec.addrSet p.assumptions ∧
    stmtAxioms dec (keyDigest bs) = optAddrSet dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_evalAssumed hok (by rwa [baOf_eq])
  rw [← keyDigest_eq_packDigest] at hs
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_evalDischargeOut_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (stmts : AggrTreeWireStmts preTbl dec) {bs : List UInt8} {t c0 : Nat}
    (hok : (aggrParseEvalDischargeOut (ofBytes bs) t c0).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := aggrParseEvalDischargeOut (ofBytes bs) t c0
    stmtSubjects dec (keyDigest bs) = dec.evalTargetSet t p.target ∧
    stmtAssumptions dec (keyDigest bs) = optAddrSet dec.addrSet p.assumptions ∧
    stmtAxioms dec (keyDigest bs) = optAddrSet dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_evalDischargeOut hok (by rwa [baOf_eq])
  rw [← keyDigest_eq_packDigest] at hs
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_check_axioms_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (stmts : AggrTreeWireStmts preTbl dec) {bs : List UInt8}
    (hok : (aggrParseCheck (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    stmtAxioms dec (keyDigest bs) = optAddrSet dec.addrSet (aggrParseCheck (ofBytes bs)).ctx.axioms := by
  have hs := stmts.stmt_check hok (by rwa [baOf_eq])
  rw [← keyDigest_eq_packDigest] at hs
  simp only [stmtAxioms, hs]

/-- Left-to-right semantic leaves across `checkEnv`, `bindingAux` (right children of
`dischargeBinding`, Shapes `13–14`), and `eqCheckAux` (right children of `dischargeEvalMode2`,
Shape `18` Mode 2). Keeps `TreeRel.checkEnvLeaves` unchanged for backwards compatibility. -/
def TreeRel.allSemanticLeaves :
    ∀ {od : Digest32Words}, TreeRel od →
      List (_root_.Aggr.TaggedLeaf (Digest32Words × ByteNode))
  | _, .ixvmLeaf od node => [⟨.checkEnv, (od, node)⟩]
  | _, .rangeRoot od node => [⟨.checkEnv, (od, node)⟩]
  | _, .wrap _ sub => sub.allSemanticLeaves
  | _, .pairFlat _ _ _ _ _ _ tL tR => tL.allSemanticLeaves ++ tR.allSemanticLeaves
  | _, .pairStructural _ _ _ _ _ _ tL tR => tL.allSemanticLeaves ++ tR.allSemanticLeaves
  | _, .dischargeBinding _ _ _ _ tL tR =>
    tL.allSemanticLeaves ++
      tR.allSemanticLeaves.map (fun lf => ⟨lf.kind.retagBinding, lf.leaf⟩)
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => tL.allSemanticLeaves ++ tR.allSemanticLeaves
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => []
  | _, .dynamicLinkNoBridge _ _ _ => []
  | _, .dynamicLinkBridge _ _ _ _ _ _ => []
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR =>
    tL.allSemanticLeaves ++
      tR.allSemanticLeaves.map (fun lf => ⟨lf.kind.retagEqCheck, lf.leaf⟩)
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => tL.allSemanticLeaves

theorem TreeRel.checkEnvProjection_allSemanticLeaves :
    ∀ {od : Digest32Words} (t : TreeRel od),
      _root_.Aggr.checkEnvProjection t.allSemanticLeaves = t.checkEnvLeaves
  | _, .ixvmLeaf _ _ => rfl
  | _, .rangeRoot _ _ => rfl
  | _, .wrap _ sub => sub.checkEnvProjection_allSemanticLeaves
  | _, .pairFlat _ _ _ _ _ _ tL tR => by
    simp only [TreeRel.allSemanticLeaves, _root_.Aggr.checkEnvProjection_append,
      TreeRel.checkEnvLeaves, tL.checkEnvProjection_allSemanticLeaves,
      tR.checkEnvProjection_allSemanticLeaves]
  | _, .pairStructural _ _ _ _ _ _ tL tR => by
    simp only [TreeRel.allSemanticLeaves, _root_.Aggr.checkEnvProjection_append,
      TreeRel.checkEnvLeaves, tL.checkEnvProjection_allSemanticLeaves,
      tR.checkEnvProjection_allSemanticLeaves]
  | _, .dischargeBinding _ _ _ _ tL _ => by
    simp only [TreeRel.allSemanticLeaves, _root_.Aggr.checkEnvProjection_append,
      _root_.Aggr.checkEnvProjection_map_retagBinding, List.append_nil,
      TreeRel.checkEnvLeaves, tL.checkEnvProjection_allSemanticLeaves]
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => by
    simp only [TreeRel.allSemanticLeaves, _root_.Aggr.checkEnvProjection_append,
      TreeRel.checkEnvLeaves, tL.checkEnvProjection_allSemanticLeaves,
      tR.checkEnvProjection_allSemanticLeaves]
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, .dynamicLinkNoBridge _ _ _ => rfl
  | _, .dynamicLinkBridge _ _ _ _ _ _ => rfl
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _ => by
    simp only [TreeRel.allSemanticLeaves, _root_.Aggr.checkEnvProjection_append,
      _root_.Aggr.checkEnvProjection_map_retagEqCheck, List.append_nil,
      TreeRel.checkEnvLeaves, tL.checkEnvProjection_allSemanticLeaves]
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => by
    simp only [TreeRel.allSemanticLeaves, TreeRel.checkEnvLeaves,
      tL.checkEnvProjection_allSemanticLeaves]

theorem TreeRel.allSemanticLeaves_subset_leaves :
    ∀ {od : Digest32Words} (t : TreeRel od)
      (lf : _root_.Aggr.TaggedLeaf (Digest32Words × ByteNode)),
      lf ∈ t.allSemanticLeaves → lf.leaf ∈ t.leaves
  | _, .ixvmLeaf _ _, _, h => by
    rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self
  | _, .rangeRoot _ _, _, h => by
    rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self
  | _, .wrap _ sub, lf, h => sub.allSemanticLeaves_subset_leaves lf h
  | _, .pairFlat _ _ _ _ _ _ tL tR, lf, h =>
    (List.mem_append.mp h).elim
      (fun hL => List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf hL))
      (fun hR => List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves lf hR))
  | _, .pairStructural _ _ _ _ _ _ tL tR, lf, h =>
    (List.mem_append.mp h).elim
      (fun hL => List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf hL))
      (fun hR => List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves lf hR))
  | _, .dischargeBinding _ _ _ _ tL tR, lf, h => by
    rcases List.mem_append.mp h with hL | hR
    · exact List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf hL)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hR
      exact List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves g hg)
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, lf, h =>
    (List.mem_append.mp h).elim
      (fun hL => List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf hL))
      (fun hR => List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves lf hR))
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, _, h => nomatch h
  | _, .dynamicLinkNoBridge _ _ _, _, h => nomatch h
  | _, .dynamicLinkBridge _ _ _ _ _ _, _, h => nomatch h
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR, lf, h => by
    rcases List.mem_append.mp h with hL | hR
    · exact List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf hL)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hR
      exact List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves g hg)
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _, lf, h =>
    List.mem_append_left _ (tL.allSemanticLeaves_subset_leaves lf h)

/-- Full `CheckEnv` axiom-tracking predicate covering Shapes `0–9`, `12`, `13–14`
(`dischargeBinding`), `15` (`crossBinding`), and `18` (`dischargeEvalMode2` &
`dischargeEvalMode3a`), tracking `tR` of `dischargeEvalMode2` as an `@Eq` `Claim.check` auxiliary
subtree whose axioms merge into the root. Keeps `IsCheckEnvAxTree` unchanged. -/
def IsCheckEnvAxWithEqTree : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf _ _ => True
  | _, .rangeRoot _ _ => True
  | _, .wrap _ sub => IsCheckEnvAxWithEqTree sub
  | _, .pairFlat _ _ _ _ _ _ tL tR => IsCheckEnvAxWithEqTree tL ∧ IsCheckEnvAxWithEqTree tR
  | _, .pairStructural _ _ _ _ _ _ tL tR => IsCheckEnvAxWithEqTree tL ∧ IsCheckEnvAxWithEqTree tR
  | _, .dischargeBinding _ _ _ _ tL _ => IsCheckEnvAxWithEqTree tL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => IsCheckEnvAxWithEqTree tL ∧ IsCheckEnvAxWithEqTree tR
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _ => False
  | _, .dynamicLinkNoBridge _ _ _ => False
  | _, .dynamicLinkBridge _ _ _ _ _ _ => False
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR =>
    IsCheckEnvAxWithEqTree tL ∧ IsCheckEnvAxWithEqTree tR
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _ => IsCheckEnvAxWithEqTree tL

theorem IsCheckEnvAxTree.toAxWithEqTree : ∀ {od : Digest32Words} {t : TreeRel od},
    IsCheckEnvAxTree t → IsCheckEnvAxWithEqTree t
  | _, .ixvmLeaf _ _, h => h
  | _, .rangeRoot _ _, h => h
  | _, .wrap _ sub, h => IsCheckEnvAxTree.toAxWithEqTree (t := sub) h
  | _, .pairFlat _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toAxWithEqTree (t := tL) h.1, IsCheckEnvAxTree.toAxWithEqTree (t := tR) h.2⟩
  | _, .pairStructural _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toAxWithEqTree (t := tL) h.1, IsCheckEnvAxTree.toAxWithEqTree (t := tR) h.2⟩
  | _, .dischargeBinding _ _ _ _ tL _, hL => IsCheckEnvAxTree.toAxWithEqTree (t := tL) hL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxTree.toAxWithEqTree (t := tL) h.1, IsCheckEnvAxTree.toAxWithEqTree (t := tR) h.2⟩
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, h => h
  | _, .dynamicLinkNoBridge _ _ _, h => h
  | _, .dynamicLinkBridge _ _ _ _ _ _, h => h
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h => False.elim h
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _, hL =>
    IsCheckEnvAxTree.toAxWithEqTree (t := tL) hL

theorem IsCheckEnvAxWithEqTree.toJoinTreePred : ∀ {od : Digest32Words} {t : TreeRel od},
    IsCheckEnvAxWithEqTree t → IsCheckEnvJoinTree t
  | _, .ixvmLeaf _ _, h => h
  | _, .rangeRoot _ _, h => h
  | _, .wrap _ sub, h => IsCheckEnvAxWithEqTree.toJoinTreePred (t := sub) h
  | _, .pairFlat _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) h.1,
     IsCheckEnvAxWithEqTree.toJoinTreePred (t := tR) h.2⟩
  | _, .pairStructural _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) h.1,
     IsCheckEnvAxWithEqTree.toJoinTreePred (t := tR) h.2⟩
  | _, .dischargeBinding _ _ _ _ tL _, hL => IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) hL
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, h =>
    ⟨IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) h.1,
     IsCheckEnvAxWithEqTree.toJoinTreePred (t := tR) h.2⟩
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, h => h
  | _, .dynamicLinkNoBridge _ _ _, h => h
  | _, .dynamicLinkBridge _ _ _ _ _ _, h => h
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _, h =>
    IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) h.1
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _, hL =>
    IsCheckEnvAxWithEqTree.toJoinTreePred (t := tL) hL

/-- Construct a semantic `_root_.Aggr.JoinTree` on `_root_.Address` from any valid
`CheckEnv`-joinable `TreeRel` under witness-local `AggrTreeCommitments` and
`AggrTreeWireStmts`. -/
def TreeRel.toJoinTree {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {ap : AllowedParams}
    {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      TreeRelValid kb ixvmTbl ap ad t →
      PreimagesIn t.preimages preTbl →
      IsCheckEnvJoinTree t →
      _root_.Aggr.JoinTree
        (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
        (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
        (stmtSubjects dec od) (stmtAssumptions dec od)
  | _, .ixvmLeaf od node, _, _, _ => .leaf (od, node)
  | _, .rangeRoot od node, _, _, _ => .leaf (od, node)
  | _, .wrap _ sub, hv, hsub, hce => sub.toJoinTree dec com stmts hv hsub hce
  | _, .pairFlat _ _ l r o w tL tR, hv, hsub, hce =>
    .join
      (tL.toJoinTree dec com stmts hv.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.1)
      (tR.toJoinTree dec com stmts hv.2.2.2.2.2
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.2)
      (by
        obtain ⟨okL, okR, okO, hw, _, _⟩ := hv
        have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mw : PreimagesIn w.preimages preTbl :=
          fun x hx => hsub x (by simp [TreeRel.preimages, hx])
        have hJ := (hw.addrJoinRel com.addrSet_canonical mw).1
        obtain ⟨sL, aL, _⟩ := stmt_checkEnv_eq stmts okL ml
        obtain ⟨sR, aR, _⟩ := stmt_checkEnv_eq stmts okR mr
        obtain ⟨sO, aO, _⟩ := stmt_checkEnv_eq stmts okO mo
        rwa [sL, aL, sR, aR, sO, aO])
  | _, .pairStructural _ _ l r o w tL tR, hv, hsub, hce =>
    .join
      (tL.toJoinTree dec com stmts hv.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.1)
      (tR.toJoinTree dec com stmts hv.2.2.2.2.2
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.2)
      (by
        obtain ⟨okL, okR, okO, hw, _, _⟩ := hv
        have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
        have mw : PreimagesIn
            (w.preimages (aggrParseCheckEnv (ofBytes l)) (aggrParseCheckEnv (ofBytes r))) preTbl :=
          fun x hx => hsub x (by simp [TreeRel.preimages, hx])
        have hJ := (hw.addrStructuralJoinRel com.addrSet_canonical com.addrSet_nodeHash
          com.addrSet_merklePath mw).1.toJoinRel
        obtain ⟨sL, aL, _⟩ := stmt_checkEnv_eq stmts okL ml
        obtain ⟨sR, aR, _⟩ := stmt_checkEnv_eq stmts okR mr
        obtain ⟨sO, aO, _⟩ := stmt_checkEnv_eq stmts okO mo
        rwa [sL, aL, sR, aR, sO, aO])
  | _, .dischargeBinding _ l _ o tL _, hv, hsub, hceL =>
    .wrap
      (by
        obtain ⟨⟨okC, _, _, _, _, okO, _, hrt, _⟩, _, _⟩ := hv
        obtain ⟨sL, _, _⟩ := stmt_checkEnv_eq stmts okC (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sO, _, _⟩ := stmt_checkEnv_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [sL, sO, hrt]; exact fun _ => Iff.rfl)
      (by
        obtain ⟨⟨okC, _, _, _, _, okO, _, _, hasm⟩, _, _⟩ := hv
        obtain ⟨_, aL, _⟩ := stmt_checkEnv_eq stmts okC (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨_, aO, _⟩ := stmt_checkEnv_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [aL, aO, hasm]; exact fun _ => Iff.rfl)
      (tL.toJoinTree dec com stmts hv.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hceL)
  | _, .crossBinding l r o _ _ _ _ _ tL tR, hv, hsub, hce =>
    .join
      (tL.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.1)
      (tR.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hce.2)
      (by
        obtain ⟨okL, okR, okO, _, _, _, _, _, _, _, _, _, _, _, hrtO, haL, haR, haO, _, _⟩ := hv
        obtain ⟨sL, aL, _⟩ := stmt_checkEnv_eq stmts okL (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sR, aR, _⟩ := stmt_checkEnv_eq stmts okR (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sO, aO, _⟩ := stmt_checkEnv_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        have mnd : aggrNodePreimage (aggrParseCheckEnv (ofBytes l)).root
            (aggrParseCheckEnv (ofBytes r)).root ∈ preTbl :=
          hsub _ (by simp [TreeRel.preimages])
        rw [sL, aL, sR, aR, sO, aO, haL, haR, haO]
        exact _root_.Aggr.JoinRel.of_closed_union fun x => by
          rw [hrtO]; exact com.addrSet_nodeHash mnd)
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkNoBridge _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkBridge _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dischargeEvalMode2 _ _ l _ o _ _ _ _ _ _ _ _ _ _ tL _, hv, hsub, hceL =>
    .wrap
      (by
        obtain ⟨ok0, okO, _, _, eTgt, _⟩ := hv
        obtain ⟨sL, _, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sO, _, _⟩ := stmt_evalDischargeOut_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by
        obtain ⟨ok0, okO, _, _, _, eAsm, _⟩ := hv
        obtain ⟨_, aL, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨_, aO, _⟩ := stmt_evalDischargeOut_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (tL.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hceL)
  | _, .dischargeEvalMode3a _ l _ o _ _ _ _ _ _ _ tL _, hv, hsub, hceL =>
    .wrap
      (by
        obtain ⟨ok0, okO, _, _, eTgt, _⟩ := hv
        obtain ⟨sL, _, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sO, _, _⟩ := stmt_evalDischargeOut_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by
        obtain ⟨ok0, okO, _, _, _, eAsm, _⟩ := hv
        obtain ⟨_, aL, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨_, aO, _⟩ := stmt_evalDischargeOut_eq stmts okO (hsub _ (by simp [TreeRel.preimages]))
        rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (tL.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hceL)

/-- The in-order leaves of `t.toJoinTree` are literally `t.checkEnvLeaves`. -/
theorem TreeRel.toJoinTree_leaves {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {ap : AllowedParams}
    {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec) :
    ∀ {od : Digest32Words} (t : TreeRel od)
      (hv : TreeRelValid kb ixvmTbl ap ad t)
      (hsub : PreimagesIn t.preimages preTbl)
      (hce : IsCheckEnvJoinTree t),
      (t.toJoinTree dec com stmts hv hsub hce).leaves = t.checkEnvLeaves
  | _, .ixvmLeaf _ _, _, _, _ => rfl
  | _, .rangeRoot _ _, _, _, _ => rfl
  | _, .wrap _ sub, hv, hsub, hce => sub.toJoinTree_leaves dec com stmts hv hsub hce
  | _, .pairFlat _ _ _ _ _ _ tL tR, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    rw [tL.toJoinTree_leaves, tR.toJoinTree_leaves]
  | _, .pairStructural _ _ _ _ _ _ tL tR, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    rw [tL.toJoinTree_leaves, tR.toJoinTree_leaves]
  | _, .dischargeBinding _ _ _ _ tL _, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    exact tL.toJoinTree_leaves dec com stmts _ _ _
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    rw [tL.toJoinTree_leaves, tR.toJoinTree_leaves]
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkNoBridge _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkBridge _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL _, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    exact tL.toJoinTree_leaves dec com stmts _ _ _
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL _, _, _, _ => by
    simp only [TreeRel.toJoinTree, _root_.Aggr.JoinTree.leaves, TreeRel.checkEnvLeaves]
    exact tL.toJoinTree_leaves dec com stmts _ _ _

/-- In-order assumption discharge (`_root_.Aggr.InorderDischarged`) on `t.checkEnvLeaves`. -/
theorem TreeRel.inorderDischarged {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {ap : AllowedParams}
    {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec)
    {od : Digest32Words} (t : TreeRel od)
    (hv : TreeRelValid kb ixvmTbl ap ad t)
    (hsub : PreimagesIn t.preimages preTbl)
    (hce : IsCheckEnvJoinTree t) :
    _root_.Aggr.InorderDischarged
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      t.checkEnvLeaves (stmtSubjects dec od) (stmtAssumptions dec od) := by
  rw [← t.toJoinTree_leaves dec com stmts hv hsub hce]
  exact (t.toJoinTree dec com stmts hv hsub hce).inorder_discharged

/-- In-order assumption discharge together with exact user-axiom union
(`_root_.Aggr.InorderDischargedAx`) on `t.checkEnvLeaves` for `IsCheckEnvAxTree` trees. -/
theorem TreeRel.inorderDischargedAx {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {ap : AllowedParams}
    {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      TreeRelValid kb ixvmTbl ap ad t →
      PreimagesIn t.preimages preTbl →
      IsCheckEnvAxTree t →
      _root_.Aggr.InorderDischargedAx
        (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
        (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
        (fun lf : Digest32Words × ByteNode => stmtAxioms dec lf.1)
        t.checkEnvLeaves (stmtSubjects dec od) (stmtAssumptions dec od) (stmtAxioms dec od)
  | _, .ixvmLeaf od node, _, _, _ => _root_.Aggr.InorderDischargedAx.singleton _ _ _ (od, node)
  | _, .rangeRoot od node, _, _, _ => _root_.Aggr.InorderDischargedAx.singleton _ _ _ (od, node)
  | _, .wrap _ sub, hv, hsub, hce => sub.inorderDischargedAx dec com stmts hv hsub hce
  | _, .pairFlat _ _ l r o w tL tR, hv, hsub, hce => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mw : PreimagesIn w.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨hJ, hAx⟩ := hw.addrJoinRel com.addrSet_canonical mw
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    exact _root_.Aggr.inorder_discharge_ax_of_joinRel
      (tL.inorderDischargedAx dec com stmts hvL msL hceL)
      (tR.inorderDischargedAx dec com stmts hvR msR hceR)
      (by rwa [sL, aL, sR, aR, sO, aO])
      (by rwa [xL, xR, xO])
  | _, .pairStructural _ _ l r o w tL tR, hv, hsub, hce => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mw : PreimagesIn
        (w.preimages (aggrParseCheckEnv (ofBytes l)) (aggrParseCheckEnv (ofBytes r))) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨hJ, hAx⟩ := hw.addrStructuralJoinRel com.addrSet_canonical com.addrSet_nodeHash
      com.addrSet_merklePath mw
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    exact _root_.Aggr.inorder_discharge_ax_of_structuralJoinRel
      (tL.inorderDischargedAx dec com stmts hvL msL hceL)
      (tR.inorderDischargedAx dec com stmts hvR msR hceR)
      (by rwa [sL, aL, sR, aR, sO, aO])
      (by rwa [xL, xR, xO])
  | _, .dischargeBinding _ l _ o tL _, hv, hsub, hceL => by
    obtain ⟨⟨okC, _, _, _, _, okO, hctx, hrt, hasm⟩, hvL, _⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okC ml
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have ih := tL.inorderDischargedAx dec com stmts hvL msL hceL
    have hax : (aggrParseCheckEnv (ofBytes o)).ctx.axioms =
        (aggrParseCheckEnv (ofBytes l)).ctx.axioms := by simp [hctx]
    simpa only [TreeRel.checkEnvLeaves, sL, aL, xL, sO, aO, xO, hrt, hasm, hax] using ih
  | _, .crossBinding l r o _ _ tl tr to_ tL tR, hv, hsub, hce => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, _, _, _, _, _, _, _, _, _, haxOk, _, hrtO, haL, haR, haO, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mnd : aggrNodePreimage (aggrParseCheckEnv (ofBytes l)).root
        (aggrParseCheckEnv (ofBytes r)).root ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages])
    have maxP : PreimagesIn (axiomMergePreimages tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical maxP haxOk
    have hJ : _root_.Aggr.JoinRel
        (stmtSubjects dec (keyDigest l)) (stmtAssumptions dec (keyDigest l))
        (stmtSubjects dec (keyDigest r)) (stmtAssumptions dec (keyDigest r))
        (stmtSubjects dec (keyDigest o)) (stmtAssumptions dec (keyDigest o)) := by
      rw [sL, aL, sR, aR, sO, aO, haL, haR, haO]
      exact _root_.Aggr.JoinRel.of_closed_union fun x => by
        rw [hrtO]; exact com.addrSet_nodeHash mnd
    exact _root_.Aggr.inorder_discharge_ax_of_joinRel
      (tL.inorderDischargedAx dec com stmts hvL msL hceL)
      (tR.inorderDischargedAx dec com stmts hvR msR hceR)
      hJ (by rwa [xL, xR, xO])
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkNoBridge _ _ _, _, _, hce => False.elim hce
  | _, .dynamicLinkBridge _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, hce => False.elim hce
  | _, .dischargeEvalMode3a _ l _ o _ _ _ _ _ _ _ tL _, hv, hsub, hceL => by
    obtain ⟨ok0, okO, _, _, eTgt, eAsm, _, _, _, _, _, _, hm3, hvL, _⟩ := hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haxEq⟩ := hm3
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_evalAssumed_eq stmts ok0 ml
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts okO mo
    have ih := tL.inorderDischargedAx dec com stmts hvL msL hceL
    simpa only [TreeRel.checkEnvLeaves, sL, aL, xL, sO, aO, xO, eTgt, eAsm, haxEq] using ih

/-- Build a `_root_.Aggr.JoinTree` using `canonicalAggrDecodersOn sum.preimages` directly from a
valid `TreeSummaryRel`, a rooted `TreeRel`, `¬ Collision sum.hashed`, and
`NoZeroMerkleOn sum.preimages` (no external decoder hypothesis). -/
def fixedTraversal_checkEnv_joinTree {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s}
    {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn sum.preimages
    _root_.Aggr.JoinTree
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      (stmtSubjects dec od) (stmtAssumptions dec od) :=
  let hB := hvSum.blake3BindingOn nc hnoZero
  t.toJoinTree (canonicalAggrDecodersOn sum.preimages)
    (canonicalAggrDecodersOn_commitments hB) (canonicalAggrDecodersOn_wireStmts hB)
    hvt hpre hce

/-- Tree-order in-order assumption discharge for a valid `CheckEnv`-joinable `TreeRel` under
`¬ Collision sum.hashed` and `NoZeroMerkleOn sum.preimages`, with no global `WellFounded Dep`. -/
theorem fixedTraversal_checkEnv_inorder_discharged {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn sum.preimages
    t.checkEnvLeaves ≠ [] ∧
    _root_.Aggr.InorderDischarged
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      t.checkEnvLeaves (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.blake3BindingOn nc hnoZero
  let dec := canonicalAggrDecodersOn sum.preimages
  have hlf := t.toJoinTree_leaves dec (canonicalAggrDecodersOn_commitments hB)
    (canonicalAggrDecodersOn_wireStmts hB) hvt hpre hce
  rw [← hlf]
  exact ⟨(t.toJoinTree dec _ _ hvt hpre hce).leaves_ne_nil,
    (t.toJoinTree dec _ _ hvt hpre hce).inorder_discharged⟩

/-- Tree-order cut composition over `fixedTraversal_checkEnv_joinTree`: discharges all inter-leaf
assumptions in left-to-right tree order without assuming a global `WellFounded Dep`. -/
theorem fixedTraversal_cut_compose_of_joinTree {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    {Holds : (_root_.Address → Prop) → (_root_.Address → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn sum.preimages
      Holds (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn sum.preimages
    Holds (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.blake3BindingOn nc hnoZero
  let dec := canonicalAggrDecodersOn sum.preimages
  let jt := fixedTraversal_checkEnv_joinTree hvSum t hvt hpre hce nc hnoZero
  have hlf : jt.leaves = t.checkEnvLeaves :=
    t.toJoinTree_leaves dec (canonicalAggrDecodersOn_commitments hB)
      (canonicalAggrDecodersOn_wireStmts hB) hvt hpre hce
  exact _root_.Aggr.cut_compose_of_joinTree hMono hCut jt (fun lf h => hLeaves lf (hlf ▸ h))

/-- Closed-root specialization of `fixedTraversal_cut_compose_of_joinTree`. -/
theorem fixedTraversal_cut_compose_of_joinTree_closed {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    {Holds : (_root_.Address → Prop) → (_root_.Address → Prop) → Prop}
    (hMono : ∀ {S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) → Holds S A → Holds S' A')
    (hCut : ∀ {SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds SL AL → Holds SR AR → Holds (fun x => SL x ∨ SR x) AL)
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hEmpty : ∀ x, ¬ stmtAssumptions (canonicalAggrDecodersOn sum.preimages) od x)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn sum.preimages
      Holds (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    Holds (stmtSubjects (canonicalAggrDecodersOn sum.preimages) od) (fun _ => False) :=
  hMono (fun _ h => h) (fun x hx => False.elim (hEmpty x hx))
    (fixedTraversal_cut_compose_of_joinTree hMono hCut hvSum t hvt hpre hce nc hnoZero hLeaves)

/-- Axiom-monotone tree-order cut composition for `IsCheckEnvAxTree` trees, combining
`InorderDischargedAx` with `_root_.Aggr.cut_compose_ax_of_inorder`. -/
theorem fixedTraversal_cut_compose_ax_of_inorder {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    {Holds : (_root_.Address → Prop) → (_root_.Address → Prop) → (_root_.Address → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    (hEmptyHolds : ∀ Ax, Holds Ax (fun _ => False) (fun _ => False))
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hax : IsCheckEnvAxTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn sum.preimages
      Holds (stmtAxioms dec lf.1) (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn sum.preimages
    Holds (stmtAxioms dec od) (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.blake3BindingOn nc hnoZero
  exact _root_.Aggr.cut_compose_ax_of_inorder (Holds := Holds) hMonoAx hMono hCut hEmptyHolds
    (t.inorderDischargedAx (canonicalAggrDecodersOn sum.preimages)
      (canonicalAggrDecodersOn_commitments hB) (canonicalAggrDecodersOn_wireStmts hB)
      hvt hpre hax)
    hLeaves

/-- Full semantic-leaf in-order discharge (`_root_.Aggr.InorderDischargedFull`) across Shapes
`0–9`, `12`, `13–14` (`dischargeBinding`), `15` (`crossBinding`), and `18` (`dischargeEvalMode2`
& `dischargeEvalMode3a`), tracking `checkEnv`, `bindingAux`, and `eqCheckAux` leaves together with
exact `A7` axiom union over `checkEnv | eqCheckAux`. -/
theorem TreeRel.inorderDischargedFull {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec)
    (bindingOk eqOk : (Digest32Words × ByteNode) → Prop) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      TreeRelValid kb ixvmTbl ap ad t →
      PreimagesIn t.preimages preTbl →
      IsCheckEnvAxWithEqTree t →
      (∀ lf ∈ t.leaves, bindingOk lf) →
      (∀ lf ∈ t.leaves, eqOk lf) →
      _root_.Aggr.InorderDischargedFull
        (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
        (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
        (fun lf : Digest32Words × ByteNode => stmtAxioms dec lf.1)
        bindingOk eqOk
        t.allSemanticLeaves
        (stmtSubjects dec od) (stmtAssumptions dec od) (stmtAxioms dec od)
  | _, .ixvmLeaf od node, _, _, _, _, _ =>
    _root_.Aggr.InorderDischargedFull.singleton _ _ _ bindingOk eqOk (od, node)
  | _, .rangeRoot od node, _, _, _, _, _ =>
    _root_.Aggr.InorderDischargedFull.singleton _ _ _ bindingOk eqOk (od, node)
  | _, .wrap _ sub, hv, hsub, hce, hB, hE =>
    sub.inorderDischargedFull dec com stmts bindingOk eqOk hv hsub hce hB hE
  | _, .pairFlat _ _ l r o w tL tR, hv, hsub, hce, hB, hE => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mw : PreimagesIn w.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨hJ, hAx⟩ := hw.addrJoinRel com.addrSet_canonical mw
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    exact _root_.Aggr.inorder_discharge_full_of_joinRel
      (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
        (fun lf h => hB lf (List.mem_append_left _ h))
        (fun lf h => hE lf (List.mem_append_left _ h)))
      (tR.inorderDischargedFull dec com stmts bindingOk eqOk hvR msR hceR
        (fun lf h => hB lf (List.mem_append_right _ h))
        (fun lf h => hE lf (List.mem_append_right _ h)))
      (by rwa [sL, aL, sR, aR, sO, aO])
      (by rwa [xL, xR, xO])
  | _, .pairStructural _ _ l r o w tL tR, hv, hsub, hce, hB, hE => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mw : PreimagesIn
        (w.preimages (aggrParseCheckEnv (ofBytes l)) (aggrParseCheckEnv (ofBytes r))) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨hJ, hAx⟩ := hw.addrStructuralJoinRel com.addrSet_canonical com.addrSet_nodeHash
      com.addrSet_merklePath mw
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    exact _root_.Aggr.inorder_discharge_full_of_structuralJoinRel
      (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
        (fun lf h => hB lf (List.mem_append_left _ h))
        (fun lf h => hE lf (List.mem_append_left _ h)))
      (tR.inorderDischargedFull dec com stmts bindingOk eqOk hvR msR hceR
        (fun lf h => hB lf (List.mem_append_right _ h))
        (fun lf h => hE lf (List.mem_append_right _ h)))
      (by rwa [sL, aL, sR, aR, sO, aO])
      (by rwa [xL, xR, xO])
  | _, .dischargeBinding _ l _ o tL tR, hv, hsub, hceL, hB, hE => by
    obtain ⟨⟨okC, _, _, _, _, okO, hctx, hrt, hasm⟩, hvL, _⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okC ml
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have hax : (aggrParseCheckEnv (ofBytes o)).ctx.axioms =
        (aggrParseCheckEnv (ofBytes l)).ctx.axioms := by simp [hctx]
    exact _root_.Aggr.inorder_discharge_full_with_binding
      (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
        (fun lf h => hB lf (List.mem_append_left _ h))
        (fun lf h => hE lf (List.mem_append_left _ h)))
      (by rw [sL, sO, hrt]; exact fun _ => Iff.rfl)
      (by rw [aL, aO, hasm]; exact fun _ => Iff.rfl)
      (by rw [xL, xO, hax]; exact fun _ => Iff.rfl)
      (fun lf hm => hB lf.leaf (List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves lf hm)))
  | _, .crossBinding l r o _ _ tl tr to_ tL tR, hv, hsub, hce, hB, hE => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, _, _, _, _, _, _, _, _, _, haxOk, _, hrtO, haL, haR, haO, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mnd : aggrNodePreimage (aggrParseCheckEnv (ofBytes l)).root
        (aggrParseCheckEnv (ofBytes r)).root ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages])
    have maxP : PreimagesIn (axiomMergePreimages tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical maxP haxOk
    have hJ : _root_.Aggr.JoinRel
        (stmtSubjects dec (keyDigest l)) (stmtAssumptions dec (keyDigest l))
        (stmtSubjects dec (keyDigest r)) (stmtAssumptions dec (keyDigest r))
        (stmtSubjects dec (keyDigest o)) (stmtAssumptions dec (keyDigest o)) := by
      rw [sL, aL, sR, aR, sO, aO, haL, haR, haO]
      exact _root_.Aggr.JoinRel.of_closed_union fun x => by
        rw [hrtO]; exact com.addrSet_nodeHash mnd
    exact _root_.Aggr.inorder_discharge_full_of_joinRel
      (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
        (fun lf h => hB lf (List.mem_append_left _ h))
        (fun lf h => hE lf (List.mem_append_left _ h)))
      (tR.inorderDischargedFull dec com stmts bindingOk eqOk hvR msR hceR
        (fun lf h => hB lf (List.mem_append_right _ h))
        (fun lf h => hE lf (List.mem_append_right _ h)))
      hJ (by rwa [xL, xR, xO])
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ _ _, _, _, hce, _, _ => False.elim hce
  | _, .dynamicLinkNoBridge _ _ _, _, _, hce, _, _ => False.elim hce
  | _, .dynamicLinkBridge _ _ _ _ _ _, _, _, hce, _, _ => False.elim hce
  | _, .dischargeEvalMode2 _ _ l r o _ _ _ _ _ tl tr to_ _ _ tL tR, hv, hsub, hce, hB, hE => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨ok0, okO, _, _, eTgt, eAsm, _, _, _, _, _, _, _, okC1, _, _, _, _, _, haxOk, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have maxP : PreimagesIn (axiomMergePreimages tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_evalAssumed_eq stmts ok0 ml
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts okO mo
    have xR := stmt_check_axioms_eq stmts okC1 mr
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical maxP haxOk
    exact _root_.Aggr.inorder_discharge_full_with_eqCheck
      (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
        (fun lf h => hB lf (List.mem_append_left _ h))
        (fun lf h => hE lf (List.mem_append_left _ h)))
      (tR.inorderDischargedFull dec com stmts bindingOk eqOk hvR msR hceR
        (fun lf h => hB lf (List.mem_append_right _ h))
        (fun lf h => hE lf (List.mem_append_right _ h)))
      (by rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (by rwa [xL, xR, xO])
      (fun lf hm _ => hE lf.leaf (List.mem_append_right _ (tR.allSemanticLeaves_subset_leaves lf hm)))
  | _, .dischargeEvalMode3a _ l _ o _ _ _ _ _ _ _ tL _, hv, hsub, hceL, hB, hE => by
    obtain ⟨ok0, okO, _, _, eTgt, eAsm, _, _, _, _, _, _, hm3, hvL, _⟩ := hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haxEq⟩ := hm3
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_evalAssumed_eq stmts ok0 ml
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts okO mo
    exact (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
      (fun lf h => hB lf (List.mem_append_left _ h))
      (fun lf h => hE lf (List.mem_append_left _ h))).congr
      (by rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (by rw [xL, xO, haxEq]; exact fun _ => Iff.rfl)

/-- Full tree-order in-order assumption discharge, auxiliary binding/eq-check leaf tracking, and
exact `A7` axiom union across Shapes `0–9`, `12`, `13–14`, `15`, and `18` (both Mode 2 and
Mode 3a) under `¬ Collision sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem fixedTraversal_checkEnv_inorder_discharged_full {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hax : IsCheckEnvAxWithEqTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn sum.preimages
    _root_.Aggr.InorderDischargedFull
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAxioms dec lf.1)
      (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
      (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
      t.allSemanticLeaves
      (stmtSubjects dec od) (stmtAssumptions dec od) (stmtAxioms dec od) :=
  let hB := hvSum.blake3BindingOn nc hnoZero
  t.inorderDischargedFull (canonicalAggrDecodersOn sum.preimages)
    (canonicalAggrDecodersOn_commitments hB) (canonicalAggrDecodersOn_wireStmts hB)
    (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
    (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
    hvt hpre hax
    (fun lf h => hvSum.leavesValid lf (hlfSub h))
    (fun lf h => hvSum.leavesValid lf (hlfSub h))

/-- Axiom-monotone tree-order cut composition for `IsCheckEnvAxWithEqTree` trees (covering
Shapes `0–9`, `12`, `13–14`, `15`, and `18` Mode 2 & Mode 3a). -/
theorem fixedTraversal_cut_compose_ax_of_inorder_full {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    {Holds : (_root_.Address → Prop) → (_root_.Address → Prop) → (_root_.Address → Prop) → Prop}
    (hMonoAx : ∀ {Ax Ax' S A}, (∀ a, Ax a → Ax' a) → Holds Ax S A → Holds Ax' S A)
    (hMono : ∀ {Ax S S' A A'}, (∀ x, S' x → S x) → (∀ x, A x → A' x) →
      Holds Ax S A → Holds Ax S' A')
    (hCut : ∀ {Ax SL AL SR AR}, (∀ x, AR x → AL x ∨ SL x) →
      Holds Ax SL AL → Holds Ax SR AR → Holds Ax (fun x => SL x ∨ SR x) AL)
    (hEmptyHolds : ∀ Ax, Holds Ax (fun _ => False) (fun _ => False))
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hax : IsCheckEnvAxWithEqTree t)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn sum.preimages
      Holds (stmtAxioms dec lf.1) (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn sum.preimages
    Holds (stmtAxioms dec od) (stmtSubjects dec od) (stmtAssumptions dec od) :=
  _root_.Aggr.cut_compose_ax_of_inorder_full (Holds := Holds) hMonoAx hMono hCut hEmptyHolds
    (fixedTraversal_checkEnv_inorder_discharged_full hvSum t hvt hpre hlfSub hax nc hnoZero)
    (by
      rw [t.checkEnvProjection_allSemanticLeaves]
      exact hLeaves)

/-! ## Axiom fences (full semantic-leaf discharge) -/

/-- info: 'Refine.Aggr.FixedTraversalRel.TreeRel.inorderDischargedFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TreeRel.inorderDischargedFull

/-- info: 'Refine.Aggr.FixedTraversalRel.fixedTraversal_checkEnv_inorder_discharged_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTraversal_checkEnv_inorder_discharged_full

/-- info: 'Refine.Aggr.FixedTraversalRel.fixedTraversal_cut_compose_ax_of_inorder_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTraversal_cut_compose_ax_of_inorder_full

/-! ## Section 7: Full 19-shape `_root_.Aggr.AggrDerivation19` and leaf-acyclic soundness -/

/-- Semantic instance type matching `AggregateSpec.AggrTreeDecoders`. -/
abbrev AggrSem :=
  _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry

/-- Batch-claim type matching `AggregateSpec.AggrTreeBuildCtx`. -/
abbrev BatchClaimTy :=
  Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop

/-- Base-leaf and external-link semantic hooks (never recursive aggregation steps) for lifting a
`TreeRel` into `_root_.Aggr.AggrDerivation19`. -/
structure FixedLeafProps (sem : AggrSem) (kb : ByteArray) (kA kV : Key) (idxV : Nat)
    (preTbl : List ByteArray) (dec : AggrTreeDecoders) : Prop where
  leaf_sound : ∀ {od : Digest32Words} {node : ByteNode},
    LeafChildGates kA kV idxV kb od node →
    AggregateSpec.IxvmLeafFact sem (dec.stmtOfDigest od)
  bindingClass_sound : ∀ {binding : DigestBytes} {bindingBytes : ByteList},
    (aggrBindingClass binding bindingBytes).ok = 1 →
    sem.LiteralClassOf (digestBytesToAddress binding)
      (digestBytesToAddress (aggrBindingClass binding bindingBytes).cls)
  dynLink_valid : ∀ {vkBytes claimBytes : ByteArray} {o : List UInt8},
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o →
    (let pDL := aggrParseDynamicLink (ofBytes o)
     match pDL.bridge with
     | .noBridge => True
     | .someBridge spec binding _ codec certConst =>
       aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
       ∃ bBytes : List UInt8,
         FixedBindingPrim.BridgeCertRel spec binding certConst bBytes ∧
         _root_.Aggr.AggrNodeHolds sem (dec.stmtOfDigest (keyDigest bBytes))) →
    sem.DynamicLinkValid (dec.dynLinkOf (aggrParseDynamicLink (ofBytes o)))
  eqCheck_to_evalValid : ∀ {binding constAddr remLeaf : DigestBytes}
    {Ax : _root_.Address → Prop} {leafBytes bindBytes recBytes : ByteList},
    let pLeaf := aggrParseEvalAssumption leafBytes
    byteListToByteArray leafBytes ∈ preTbl →
    packDigest (blake3HashBytes leafBytes) = packAddress remLeaf →
    pLeaf.ok = 1 →
    aggrVerifyEqCheckRecord constAddr binding pLeaf.lhs pLeaf.rhs pLeaf.typ
      bindBytes recBytes = 1 →
    sem.Checked (digestBytesToAddress binding) Ax (fun _ => False) (fun _ => False)
      (digestBytesToAddress constAddr) →
    sem.EvalValid (digestBytesToAddress binding) Ax (dec.evalLeafOf remLeaf)
  linkedRecords_sound : ∀ {p0 : ParseEvalAssumedOut} {pDL : ParseDynamicLinkOut}
    {pLeaf : ParseEvalAssumptionOut}
    {remLeaf dlSpec dlBind tgtConst certConst leafVk : DigestBytes}
    {codec leafEntry : U64Bytes} {leafBytes : ByteList},
    byteListToByteArray leafBytes ∈ preTbl →
    aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind ∈ preTbl →
    packDigest (blake3HashBytes leafBytes) = packAddress remLeaf →
    aggrParseEvalAssumption leafBytes = pLeaf →
    pLeaf.ok = 1 →
    pLeaf.circuit = .someCircuitRef leafVk leafEntry →
    pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst →
    pDL.vkDigest = leafVk →
    pDL.entryIdx = leafEntry →
    dlSpec = p0.ctx.spec →
    dlBind = p0.ctx.binding →
    codec = u64BytesOfU32 1 →
    aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1 →
    aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1 →
    sem.LinkedRecords (dec.dynLinkOf pDL) (digestBytesToAddress p0.ctx.binding)
      (dec.evalLeafOf remLeaf)
      (dec.linkedEntryOf (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind))

/-- Witness-table coverage of every `0xE8 0x0E` `EvalAssumption` leaf in any Shape 18 node's
input `evalAssumptions` tree (matching `AggregateSpec.StepEvalPreimagesIn`). Trivially `True`
for trees containing no Shape 18 node. -/
def TreeRel.EvalPreimagesIn (preTbl : List ByteArray) : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf _ _ => True
  | _, .rangeRoot _ _ => True
  | _, .wrap _ sub => sub.EvalPreimagesIn preTbl
  | _, .pairFlat _ _ _ _ _ _ tL tR => tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .pairStructural _ _ _ _ _ _ tL tR => tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .dischargeBinding _ _ _ _ tL tR => tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR => tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .dynamicLinkNoBridge _ _ _ => True
  | _, .dynamicLinkBridge _ _ _ _ _ tB => tB.EvalPreimagesIn preTbl
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ E0 _ tL tR =>
    (∀ d, digestBytesListMem d E0 → AggregateSpec.HasEvalPreimageIn preTbl d) ∧
    tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ E0 _ tL tR =>
    (∀ d, digestBytesListMem d E0 → AggregateSpec.HasEvalPreimageIn preTbl d) ∧
    tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl

private theorem deriv19_of_leafFact {sem : AggrSem} {batchClaim : BatchClaimTy} {stmt}
    (hf : AggregateSpec.IxvmLeafFact sem stmt) :
    _root_.Aggr.AggrDerivation19 sem batchClaim stmt := by
  cases hf with
  | checkEnv hL => exact .leaf hL
  | bindingLeaf hB => exact .bindingLeaf hB
  | evalDischargerLeaf hE => exact .evalDischargerLeaf hE

private theorem linkedMerge_some_sound {preTbl : List ByteArray}
    {L : DigestBytes → (Ix.DynamicLink.LinkedCircuitEntry → Prop)}
    {entryOf : DigestBytes → Ix.DynamicLink.LinkedCircuitEntry}
    (hLeaf : ∀ e x, aggrLeafPreimage e ∈ preTbl → (L (aggrLeafHash e) x ↔ x = entryOf e))
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) preTbl →
      ∀ x, L r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ entryOf d = x)
    {prev out : OptAddr} {e : DigestBytes} {pt ot : ByteList}
    (hvE : CompressWrapSpec.ValidDigestBytes e)
    (heLeaf : aggrLeafPreimage e ∈ preTbl)
    (hPt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves pt)) preTbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves ot)) preTbl)
    (hok : aggrAssertLinkedMerge prev (.some e) out pt ot = 1) :
    _root_.Aggr.LinkedMergeRel (optLinkedSet L prev) (entryOf e) (optLinkedSet L out) := by
  unfold aggrAssertLinkedMerge at hok
  cases out with
  | none => cases hok
  | some outRoot =>
    dsimp only at hok
    cases prev with
    | none =>
      have heq := (digestBytesEq_eq_one_iff (aggrLeafHash e) outRoot).mp hok
      subst heq
      intro x; simp [optLinkedSet, hLeaf e x heLeaf]
    | some prevRoot =>
      dsimp only at hok
      by_cases hps : digestBytesEq prevRoot (aggrLeafHash e) = 1
      · simp only [hps, beq_self_eq_true, ↓reduceIte] at hok
        have hp1 := (digestBytesEq_eq_one_iff prevRoot (aggrLeafHash e)).mp hps
        have hp2 := (digestBytesEq_eq_one_iff prevRoot outRoot).mp hok
        subst hp1; subst hp2
        intro x; simp [optLinkedSet, hLeaf e x heLeaf]
      · have hpsf : (digestBytesEq prevRoot (aggrLeafHash e) == 1) = false := beq_false_of_ne hps
        simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · rename_i hts
          simp only [Bool.and_eq_true, beq_iff_eq] at hts
          obtain ⟨hpt, hot⟩ := hts
          have hvp := (AggregateSpec.aggrCheckCanonicalTree_sound prevRoot pt hpt).2.1
          have hun := AggregateSpec.aggrAssertUnion_sound hvp
            (show ValidDigestList (.cons e .nil) from ⟨hvE, trivial⟩) hok
          have hcP := hCan hpt (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hpt]; exact hPt)
          have hcO := hCan hot (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hot]; exact hOt)
          intro x
          simp only [optLinkedSet, hcP, hcO]
          constructor
          · rintro ⟨d, hd, rfl⟩
            rcases (hun d).mp hd with hdp | hde
            · exact .inl ⟨d, hdp, rfl⟩
            · simp only [digestBytesListMem, AggregateSpec.digestBytesListToList, List.mem_singleton] at hde
              subst hde; exact .inr rfl
          · rintro (⟨d, hdp, rfl⟩ | rfl)
            · exact ⟨d, (hun d).mpr (.inl hdp), rfl⟩
            · exact ⟨e, (hun e).mpr (.inr List.mem_cons_self), rfl⟩
        · cases hok

private theorem evalRemoveRel_decoded {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (com : AggrTreeCommitments preTbl dec)
    {r0 : DigestBytes} {rOut : OptAddr} {tb0 tbOut : List UInt8} {E0 EOut : DigestBytesList}
    (h0 : aggrCheckCanonicalTree r0 (ofBytes tb0) = ⟨1, E0, .nil⟩)
    (hO : aggrCheckOptionalTree rOut (ofBytes tbOut) = ⟨1, EOut, .nil⟩)
    (hrem : (aggrExtractRemovedLeaf E0 EOut).ok = 1)
    (hp0 : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tb0))) preTbl)
    (hpO : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tbOut))) preTbl)
    (hEvalPre : ∀ d, digestBytesListMem d E0 → AggregateSpec.HasEvalPreimageIn preTbl d) :
    _root_.Aggr.EvalRemoveRel (dec.evalSet r0) (optEvalSet dec.evalSet rOut)
      (dec.evalLeafOf (aggrExtractRemovedLeaf E0 EOut).removed) := by
  have hok0 : (aggrCheckCanonicalTree r0 (ofBytes tb0)).ok = 1 := by rw [h0]
  have cs0 := AggregateSpec.aggrCheckCanonicalTree_sound r0 (ofBytes tb0) hok0
  rw [h0] at cs0
  have hokO : (aggrCheckOptionalTree rOut (ofBytes tbOut)).ok = 1 := by rw [hO]
  have csO := AggregateSpec.aggrCheckOptionalTree_sound rOut (ofBytes tbOut) hokO
  rw [hO] at csO
  have hR := AggregateSpec.aggrExtractRemovedLeaf_sound E0 EOut cs0.2.2.1 hrem
  have he0 : ∀ e, dec.evalSet r0 e ↔ ∃ d, digestBytesListMem d E0 ∧ dec.evalLeafOf d = e := by
    simpa [h0] using com.evalSet_canonical hok0
      (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hok0]; exact hp0)
  have heO : ∀ e, optEvalSet dec.evalSet rOut e ↔
      ∃ d, digestBytesListMem d EOut ∧ dec.evalLeafOf d = e := by
    cases rOut with
    | none =>
      have hnil := csO.2.2.1 rfl
      subst hnil
      intro e; simp [optEvalSet, digestBytesListMem, AggregateSpec.digestBytesListToList]
    | some ro =>
      dsimp only [aggrCheckOptionalTree] at hO hokO
      simpa [optEvalSet, hO] using com.evalSet_canonical hokO
        (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hokO]; exact hpO)
  set rem := (aggrExtractRemovedLeaf E0 EOut).removed
  refine ⟨(he0 _).mpr ⟨rem, hR.removed_mem, rfl⟩, ?_, fun e => ?_⟩
  · intro hmem
    obtain ⟨d, hd, hdeq⟩ := (heO _).mp hmem
    have hd0 : digestBytesListMem d E0 := (hR.before_iff d).mpr (.inr hd)
    have heq := com.evalLeafOf_inj (validDigestBytes_mem cs0.2.1 hd0)
      (validDigestBytes_mem cs0.2.1 hR.removed_mem)
      (hEvalPre d hd0) (hEvalPre rem hR.removed_mem) hdeq
    exact hR.removed_not_after (heq ▸ hd)
  · rw [he0, heO]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases (hR.before_iff d).mp hd with rfl | hd'
      · exact .inl rfl
      · exact .inr ⟨d, hd', rfl⟩
    · rintro (rfl | ⟨d, hd', rfl⟩)
      · exact ⟨rem, hR.removed_mem, rfl⟩
      · exact ⟨d, (hR.before_iff d).mpr (.inr hd'), rfl⟩

private theorem catalogPart_decoded {preTbl : List ByteArray} {dec : AggrTreeDecoders}
    (com : AggrTreeCommitments preTbl dec) (stmts : AggrTreeWireStmts preTbl dec)
    {l tb : List UInt8} {M : DigestBytesList}
    (hp : aggrCatalogPart (keyDigest l) (ofBytes l) (ofBytes tb) = ⟨1, M, .nil⟩)
    (ml : baOf l ∈ preTbl)
    (mt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tb))) preTbl) :
    ValidDigestList M ∧
    ∃ members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop,
      (∀ m, members m ↔ ∃ d, digestBytesListMem d M ∧ dec.catalogMemberOf d = m) ∧
      ((∃ mode S Ax,
          dec.stmtOfDigest (keyDigest l) =
            .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, members m ↔ m = (mode.bindingOf, S, Ax)) ∨
        dec.stmtOfDigest (keyDigest l) = .catalogStmt members) := by
  unfold aggrCatalogPart at hp; dsimp only at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · split at hp
      · split at hp
        · cases hp
        · rename_i hce0
          have hce1 := (aggrParseCheckEnv_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hce0)
          split at hp
          · cases hp
          · rename_i hv35
            split at hp
            · cases hp
            · rename_i hasm0
              have hasm : (aggrParseCheckEnv (ofBytes l)).assumptions = .none := by
                cases ha : (aggrParseCheckEnv (ofBytes l)).assumptions with
                | none => rfl
                | some _ => simp [ha, optAddrEq] at hasm0
              cases hp
              have hval := FixedBindingPrim.aggrParseCheckEnv_validator_mem hce1
              have hne4 : (aggrParseCheckEnv (ofBytes l)).ctx.validator ≠ 4 := by
                intro h4
                simp [h4] at hv35
              have hs := stmts.stmt_checkEnv hce1 (by rwa [baOf_eq])
              dsimp only at hs
              rw [← keyDigest_eq_packDigest, hasm] at hs
              have hcm := com.catalogMemberOf_checkEnv hce1 (by rwa [baOf_eq])
              have hdis : (checkEnvModeOf (aggrParseCheckEnv (ofBytes l)).ctx.validator
                  (digestBytesToAddress (aggrParseCheckEnv (ofBytes l)).ctx.binding)).isBindingDischarged = true ∧
                  (checkEnvModeOf (aggrParseCheckEnv (ofBytes l)).ctx.validator
                  (digestBytesToAddress (aggrParseCheckEnv (ofBytes l)).ctx.binding)).bindingOf =
                  digestBytesToAddress (aggrParseCheckEnv (ofBytes l)).ctx.binding := by
                rcases hval with h | h | h
                · rw [h]; exact ⟨rfl, rfl⟩
                · exact (hne4 h).elim
                · rw [h]; exact ⟨rfl, rfl⟩
              refine ⟨⟨CompressWrapSpec.validDigestBytes_digest32ToDigestBytes _, trivial⟩,
                fun m => m = dec.catalogMemberOf (bytesToAddr (ofBytes l)),
                fun m => by simp [digestBytesListMem, AggregateSpec.digestBytesListToList, eq_comm],
                .inl ⟨_, _, _, hs, hdis.1, fun m => by rw [hcm, hdis.2]⟩⟩
      · split at hp
        · cases hp
        · rename_i hcat0
          have hcat1 := (aggrParseCatalog_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hcat0)
          have hok : (aggrCheckCanonicalTree (aggrParseCatalog (ofBytes l)).members (ofBytes tb)).ok = 1 := by
            rw [hp]
          have cs := AggregateSpec.aggrCheckCanonicalTree_sound _ _ hok
          rw [hp] at cs
          have hcan := com.catalogSet_canonical hok
            (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hok]; exact mt)
          rw [hp] at hcan
          have hs := stmts.stmt_catalog hcat1 (by rwa [baOf_eq])
          rw [← keyDigest_eq_packDigest] at hs
          exact ⟨cs.2.1, dec.catalogSet (aggrParseCatalog (ofBytes l)).members, hcan, .inr hs⟩

private theorem checkEnvModeOf_unlinked_of_345 {v : Nat} {b : _root_.Address}
    (hv : v = 3 ∨ v = 4 ∨ v = 5) : (checkEnvModeOf v b).isLinked = false := by
  rcases hv with rfl | rfl | rfl <;> rfl

/-- Construct `_root_.Aggr.AggrDerivation19` across all 19 aggregation shapes from a valid
`TreeRel` (given witness-local `AggrTreeCommitments`, `AggrTreeWireStmts`, leaf/external hooks
`FixedLeafProps`, leaf gates on `t.leaves`, and `t.EvalPreimagesIn preTbl`). -/
theorem TreeRel.toAggrDerivation19 {sem : AggrSem} {batchClaim : BatchClaimTy}
    {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxV : Nat}
    {ap : AllowedParams} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders)
    (com : AggrTreeCommitments preTbl dec)
    (stmts : AggrTreeWireStmts preTbl dec)
    (props : FixedLeafProps sem kb kA kV idxV preTbl dec) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      TreeRelValid kb ixvmTbl ap ad t →
      (∀ lf ∈ t.leaves, LeafChildGates kA kV idxV kb lf.1 lf.2) →
      PreimagesIn t.preimages preTbl →
      t.EvalPreimagesIn preTbl →
      _root_.Aggr.AggrDerivation19 sem batchClaim (dec.stmtOfDigest od)
  | _, .ixvmLeaf od node, _, hlf, _, _ =>
    deriv19_of_leafFact (props.leaf_sound (hlf (od, node) List.mem_cons_self))
  | _, .rangeRoot od node, _, hlf, _, _ =>
    deriv19_of_leafFact (props.leaf_sound (hlf (od, node) List.mem_cons_self))
  | _, .wrap _ sub, hv, hlf, hsub, hev =>
    .wrap (sub.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hv hlf hsub hev)
  | _, .pairFlat _ _ l r o w tL tR, hv, hlf, hsub, hev => by
    obtain ⟨hevL, hevR⟩ := hev
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_checkEnv okL (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    obtain ⟨_, bLR, vLR⟩ := sameContextBase_eq hw.sameBaseLR
    obtain ⟨_, bLO, vLO⟩ := sameContextBase_eq hw.sameBaseLO
    obtain ⟨hJ, hAx⟩ := hw.addrJoinRel com.addrSet_canonical
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [hsL] at ihL
    rw [hsR, ← bLR, ← vLR] at ihR
    rw [hsO, ← bLO, ← vLO]
    exact .pairFlat
      (checkEnvModeOf_unlinked_of_345 (FixedBindingPrim.aggrParseCheckEnv_validator_mem okL))
      ihL ihR hJ hAx
  | _, .pairStructural _ _ l r o w tL tR, hv, hlf, hsub, hev => by
    obtain ⟨hevL, hevR⟩ := hev
    obtain ⟨okL, okR, okO, hw, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_checkEnv okL (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    obtain ⟨_, bLR, vLR⟩ := sameContextBase_eq hw.sameBaseLR
    obtain ⟨_, bLO, vLO⟩ := sameContextBase_eq hw.sameBaseLO
    obtain ⟨hJ, hAx⟩ := hw.addrStructuralJoinRel com.addrSet_canonical com.addrSet_nodeHash
      com.addrSet_merklePath (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [hsL] at ihL
    rw [hsR, ← bLR, ← vLR] at ihR
    rw [hsO, ← bLO, ← vLO]
    exact .pairStructural
      (checkEnvModeOf_unlinked_of_345 (FixedBindingPrim.aggrParseCheckEnv_validator_mem okL))
      ihL ihR hJ hAx
  | _, .dischargeBinding _ l r o tL tR, hv, hlf, hsub, hev => by
    obtain ⟨hevL, hevR⟩ := hev
    obtain ⟨⟨okC, hv4, okB, _, hbn, okO, hctx, hrt, hasm⟩, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_checkEnv okC (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_binding okB (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    rw [hsL, hv4] at ihL
    rw [hsR, ← hbn] at ihR
    rw [hsO, hctx, ← hrt, ← hasm]
    exact .dischargeBinding ihL ihR
  | _, .crossBinding l r o bL bR tl tr to_ tL tR, hv, hlf, hsub, hev => by
    obtain ⟨hevL, hevR⟩ := hev
    obtain ⟨okL, okR, okO, vL, vR, cL, cR, cEq, _, _, bEq, vO, haxOk, _, rO, aL, aR, aO,
      hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_checkEnv okL (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    rw [hsL, aL] at ihL
    rw [hsR, aR] at ihR
    rw [hsO, aO, vO, bEq]
    have mkCls : ∀ (ctx : CheckEnvCtx) (bb : List UInt8),
        (ctx.validator = 3 ∨ ctx.validator = 5) →
        (aggrContextClass ctx (ofBytes bb)).ok = 1 →
        (checkEnvModeOf ctx.validator (digestBytesToAddress ctx.binding)).isBindingDischarged = true ∧
        (checkEnvModeOf ctx.validator (digestBytesToAddress ctx.binding) =
            .literalClass (digestBytesToAddress (aggrContextClass ctx (ofBytes bb)).cls) ∨
          sem.LiteralClassOf
            (checkEnvModeOf ctx.validator (digestBytesToAddress ctx.binding)).bindingOf
            (digestBytesToAddress (aggrContextClass ctx (ofBytes bb)).cls)) := by
      intro ctx bb hv35 hc
      rcases hv35 with h3 | h5
      · simp only [aggrContextClass, h3, show (3 == 5) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true] at hc ⊢
        exact ⟨rfl, .inr (props.bindingClass_sound hc)⟩
      · simp only [aggrContextClass, h5, beq_self_eq_true, ↓reduceIte]
        exact ⟨rfl, .inl rfl⟩
    obtain ⟨dL, kL⟩ := mkCls _ bL vL cL
    obtain ⟨dR, kR⟩ := mkCls _ bR vR cR
    rw [← cEq] at kR
    have mnd : aggrNodePreimage (aggrParseCheckEnv (ofBytes l)).root
        (aggrParseCheckEnv (ofBytes r)).root ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages])
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) haxOk
    exact .crossBinding ihL ihR dL dR kL kR (fun x => by rw [rO]; exact com.addrSet_nodeHash mnd) hAx
  | _, .catalogJoin l r o tbL tbR tbO L R O tL tR, hv, hlf, hsub, hev => by
    obtain ⟨hevL, hevR⟩ := hev
    obtain ⟨okO, hpL, hpR, htO, hu, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    obtain ⟨vL, mL, hmL, hstmtL⟩ := catalogPart_decoded com stmts hpL
      (hsub _ (by simp [TreeRel.preimages]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    obtain ⟨vR, mR, hmR, hstmtR⟩ := catalogPart_decoded com stmts hpR
      (hsub _ (by simp [TreeRel.preimages]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    have hokO : (aggrCheckCanonicalTree (aggrParseCatalog (ofBytes o)).members (ofBytes tbO)).ok = 1 := by
      rw [htO]
    have hcanO := com.catalogSet_canonical hokO
      (by rw [AggregateSpec.aggrCheckCanonicalTree_val_eq_leaves hokO]
          exact fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [htO] at hcanO
    have hun := AggregateSpec.aggrAssertUnion_sound vL vR hu
    have hsO := stmts.stmt_catalog okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsO
    rw [← keyDigest_eq_packDigest] at hsO
    rw [hsO]
    exact .catalogJoin ihL ihR hstmtL hstmtR fun m => by
      rw [hcanO, hmL, hmR]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact (hun d).mp hd |>.elim (fun h => .inl ⟨d, h, rfl⟩) (fun h => .inr ⟨d, h, rfl⟩)
      · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
        · exact ⟨d, (hun d).mpr (.inl h), rfl⟩
        · exact ⟨d, (hun d).mpr (.inr h), rfl⟩
  | _, .dynamicLinkNoBridge o _ _, hv, _, hsub, _ => by
    obtain ⟨hext, hbr⟩ := hv
    have hs := stmts.stmt_dynamicLink hext.2.2.2.2.2.1
      (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hs
    rw [← keyDigest_eq_packDigest] at hs
    rw [hs]
    exact .dynamicLink (props.dynLink_valid hext (by simp [hbr]))
  | _, .dynamicLinkBridge o _ _ _ bBytes tB, hv, hlf, hsub, hevB => by
    obtain ⟨hext, _, ⟨spec, binding, tgt, codec, certConst, hbr, har, hbrel⟩, hvB⟩ := hv
    have ihB := tB.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvB hlf
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevB
    have hHoldsB := _root_.Aggr.aggrDerivation19_invariant ihB
    have hs := stmts.stmt_dynamicLink hext.2.2.2.2.2.1
      (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hs
    rw [← keyDigest_eq_packDigest] at hs
    rw [hs]
    exact .dynamicLink (props.dynLink_valid hext (by
      simp only [hbr]
      exact ⟨har, bBytes, hbrel, hHoldsB⟩))
  | _, .dischargeEvalMode2 _ _ l r o tb0 tbOut leafBytes _ _ tl tr to_ E0 EOut tL tR,
      hv, hlf, hsub, hev => by
    obtain ⟨hEvPre, hevL, hevR⟩ := hev
    obtain ⟨ok0, okO, _, eBn, eTgt, eAsm, h0, hO, hrem, hpre, okLeaf,
      hl0, hlO, okC1, vC1, _, bC1, aC1, heqRec, haxOk, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_evalAssumed ok0 (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_check okC1 (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_evalDischargeOut okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    rw [hsL, hl0] at ihL
    rw [hsR, vC1, aC1] at ihR
    rw [hsO, hlO, ← eBn, ← eTgt, ← eAsm]
    have hChk := (_root_.Aggr.aggrDerivation19_invariant ihR).1 trivial _ rfl
    rw [← bC1] at hChk
    have hEvV := props.eqCheck_to_evalValid
      (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
      ((checkPreimageDigest_eq_one_iff _ _).mp hpre) okLeaf heqRec hChk
    have hRem := evalRemoveRel_decoded com h0 hO hrem
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hEvPre
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) haxOk
    have hiso := AggregateSpec.aggrParseEvalDischargeOut_isolation okO
    dsimp only at hiso
    cases hevo : (aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag
        (aggrParseEvalAssumed (ofBytes l)).ctx.validator).evalOpt with
    | none =>
      rw [hevo] at hRem
      rcases hiso.2.2.2.2.1 ⟨hevo, hlO⟩ with ⟨h10 | h10, h14⟩ | ⟨h10 | h10, h14⟩ <;>
        · rw [h14]; rw [h10] at ihL
          exact .dischargeEvalAll rfl ihL (.evalDischargerLeaf hEvV) hRem hAx
    | some eRoot =>
      rw [hevo] at hRem
      rcases hiso.2.2.2.2.2 ⟨⟨eRoot, hevo⟩, hlO⟩ with ⟨h10 | h10, h16⟩ | ⟨h10 | h10, h16⟩ <;>
        · rw [h16]; rw [h10] at ihL
          exact .dischargeEvalStep rfl ihL (.evalDischargerLeaf hEvV) hRem hAx
  | _, .dischargeEvalMode3a _ l r o tb0 tbOut leafBytes pl ol E0 EOut tL tR,
      hv, hlf, hsub, hev => by
    obtain ⟨hEvPre, hevL, hevR⟩ := hev
    obtain ⟨ok0, okO, _, eBn, eTgt, eAsm, h0, hO, hrem, hpre, okLeaf, okDL,
      ⟨leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
        hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout, hlm, haxEq⟩, hvL, hvR⟩ := hv
    have ihL := tL.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvL
      (fun x hx => hlf x (List.mem_append_left _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevL
    have ihR := tR.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvR
      (fun x hx => hlf x (List.mem_append_right _ hx))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevR
    have hsL := stmts.stmt_evalAssumed ok0 (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_dynamicLink okDL (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_evalDischargeOut okO (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [← keyDigest_eq_packDigest] at hsL hsR hsO
    rw [hsL] at ihL
    rw [hsR] at ihR
    rw [hsO, ← eBn, ← eTgt, ← eAsm, ← haxEq]
    have hRem := evalRemoveRel_decoded com h0 hO hrem
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hEvPre
    have mle : aggrLinkedEntryPreimage (aggrParseDynamicLink (ofBytes r)).vkDigest
        (aggrParseDynamicLink (ofBytes r)).entryIdx codec tgtConst certConst
        (aggrParseEvalAssumption (ofBytes leafBytes)).typ dlSpec dlBind ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages, linkedEntryPreimagesFor, hbr])
    have mlf : aggrLeafPreimage (aggrLinkedEntryAddr (aggrParseDynamicLink (ofBytes r)).vkDigest
        (aggrParseDynamicLink (ofBytes r)).entryIdx codec tgtConst certConst
        (aggrParseEvalAssumption (ofBytes leafBytes)).typ dlSpec dlBind) ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages, linkedEntryPreimagesFor, hbr])
    have hLR := props.linkedRecords_sound
      (by rw [baOf_eq]; exact hsub _ (by simp [TreeRel.preimages])) mle
      ((checkPreimageDigest_eq_one_iff _ _).mp hpre) rfl okLeaf
      hcirc hbr hvk hent hsp hbn hcod hin hout
    have hLM := linkedMerge_some_sound com.linkedSet_leaf com.linkedSet_canonical
      (CompressWrapSpec.validDigestBytes_digest32ToDigestBytes _) mlf
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hlm
    have hsome : ∃ x, (aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag
        (aggrParseEvalAssumed (ofBytes l)).ctx.validator).linkedOpt = .some x := by
      cases ho : (aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag
          (aggrParseEvalAssumed (ofBytes l)).ctx.validator).linkedOpt with
      | none => rw [ho] at hlm; simp [aggrAssertLinkedMerge] at hlm
      | some x => exact ⟨x, rfl⟩
    have hiso := AggregateSpec.aggrParseEvalDischargeOut_isolation okO
    dsimp only at hiso
    rcases hiso.2.2.2.1 hsome with ⟨h0v | h0v, hvO⟩ | ⟨h0v | h0v, hvO⟩ <;>
      · rw [hvO]; rw [h0v] at ihL
        exact .dischargeEvalViaDynamicLink rfl ihL ihR hRem hLR hLM

/-- Instantiate `TreeRel.toAggrDerivation19` with `canonicalAggrDecodersOn sum.preimages` directly
from `¬ Collision sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem fixedTraversal_aggrDerivation19 {sem : AggrSem} {batchClaim : BatchClaimTy}
    {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn sum.preimages)) :
    _root_.Aggr.AggrDerivation19 sem batchClaim
      ((canonicalAggrDecodersOn sum.preimages).stmtOfDigest od) :=
  let hB := hvSum.blake3BindingOn nc hnoZero
  t.toAggrDerivation19 (canonicalAggrDecodersOn sum.preimages)
    (canonicalAggrDecodersOn_commitments hB) (canonicalAggrDecodersOn_wireStmts hB)
    props hvt (fun lf h => hvSum.leavesValid lf (hlfSub h)) hpre hev

/-- Deterministic unlinked 19-shape `CheckEnv` soundness from leaf-local acyclicity alone (no
global `WellFounded sem.Dep`), combining `fixedTraversal_aggrDerivation19` with
`_root_.Aggr.aggrDerivation19_checkEnv_sound_deterministic`. -/
theorem fixedTraversal_aggrDerivation19_sound_deterministic {sem : AggrSem}
    {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s} {od : Digest32Words}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn sum.preimages))
    {mode : _root_.Aggr.ValidatorMode _root_.Address}
    {S Ax : _root_.Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hRoot : (canonicalAggrDecodersOn sum.preimages).stmtOfDigest od =
      .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False)) :
    ∀ x, S x → Valid mode.bindingOf Ax x := by
  have hd := fixedTraversal_aggrDerivation19 (batchClaim := batchClaim)
    hvSum t hvt hpre hlfSub hev nc hnoZero props
  rw [hRoot] at hd
  exact _root_.Aggr.aggrDerivation19_checkEnv_sound_deterministic hLeafWf hBatchWf hStep hDis hd

/-- Deterministic linked Mode-3a 19-shape `CheckEnv` soundness from leaf-local acyclicity alone
(no global `WellFounded sem.Dep`), combining `fixedTraversal_aggrDerivation19` with
`_root_.Aggr.aggrDerivation19_linked_checkEnv_sound_deterministic`. -/
theorem fixedTraversal_aggrDerivation19_linked_sound_deterministic {sem : AggrSem}
    {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s} {od : Digest32Words}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn sum.preimages))
    {b : _root_.Address} {S Ax : _root_.Address → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (hRoot : (canonicalAggrDecodersOn sum.preimages).stmtOfDigest od =
      .checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) :
    ∀ x, S x → Valid b Ax Linked x := by
  have hd := fixedTraversal_aggrDerivation19 (batchClaim := batchClaim)
    hvSum t hvt hpre hlfSub hev nc hnoZero props
  rw [hRoot] at hd
  exact _root_.Aggr.aggrDerivation19_linked_checkEnv_sound_deterministic hLeafWf hBatchWf hStep hd

end Refine.Aggr.FixedTraversalRel

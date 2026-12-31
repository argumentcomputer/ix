import IxCCAiur.Compression.Refine.Aggr.FixedPairRel
import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import Ix.Aggr.TreeOrder

/-! # Relation-preserving 19-shape 64-byte `B2M16` fixed traversal and tree-order composition

Upgrades `Refine.Aggr.FixedTraversal` from `FixedRangeExecution.Observed` to
`FixedShapesSpec.Observed` across all 19 aggregation shapes (`0..18`) under 64-byte `B2M16`:

* **Policy and per-node steps:** `StaticPolicyRel` pairs `FixedTraversal.StaticPolicy` with
  `FixedShapesSpec.check s = true` (with executable checker `checkStaticPolicyRel`).
  `NodeStepRel` pairs `BoundClaim` with `FixedShapesSpec.Observed` and projects to
  `FixedTraversal.NodeStep` via `FixedShapesSpec.observed_implies_rangeExecution` (`toNodeStep`).
* **Closure and rooted extraction (`extract_tree_rel`):** `TreeClosedRel` strengthens
  `FixedTraversal.TreeClosed` with the exact per-shape decoded 64-byte claim-preimage relation
  from `FixedShapesSpec.ShapeSpec` across shapes `0–9`, `12` (collapsing shapes `10–11` via
  `FixedTraversal.rangeRoot_collapse`), `13–14` (`DischargeBindingRel`), `15`
  (`CrossBindingRel`), `16` (`CatalogJoinRel`), `17` (`DynamicLinkExtRel` and optional
  `BridgeCertRel`), and `18` (`DischargeEvalRel`, Mode 2 and Mode 3a). `extract_tree_rel`
  reuses `FixedTraversal.extract_tree` via `observed_implies_rangeExecution`, collects all
  Merkle and claim preimages (`FlatPairWitness.preimages`, `StructuralPairWitness.preimages`,
  canonical trees, node hashes, 402-byte linked-entry preimages, and decoded claim bytes) into
  `sum.preimages`, embeds them into `sum.hashed` (so `FixedPairRel.no_address_collision_of_noCollision64`
  covers the entire tree unconditionally), and yields either a `Refine.Range.Collision64 sum.hashed`
  or a rooted `TreeRel od` with `TreeSummaryValidRel`.
* **Tree-order composition without global `WellFounded Dep`:** for `CheckEnv`-joinable trees
  (`IsCheckEnvJoinTree`, shapes `0–9`, `12`, `13–15`, `18`), builds `_root_.Aggr.JoinTree`,
  `_root_.Aggr.InorderDischarged`, `_root_.Aggr.InorderDischargedAx` (on `IsCheckEnvAxTree`),
  and `_root_.Aggr.InorderDischargedFull` (on `IsCheckEnvAxWithEqTree`) over
  `FixedPairRel.canonicalAggrDecodersOn64` under `¬ Collision64 sum.hashed` and
  `NoZeroMerkleOn sum.preimages`, yielding `fixedTraversal_cut_compose_of_joinTree`,
  `fixedTraversal_cut_compose_of_joinTree_closed`, `fixedTraversal_cut_compose_ax_of_inorder`,
  and `fixedTraversal_cut_compose_ax_of_inorder_full`.
* **Full 19-shape derivation:** `TreeRel.toAggrDerivation19` constructs
  `_root_.Aggr.AggrDerivation19` across all 19 shapes (requiring `TreeRel.EvalPreimagesIn` for
  Shape 18 `evalAssumptions` trees), followed by the deterministic leaf-acyclic soundness
  corollaries `fixedTraversal_aggrDerivation19_sound_deterministic` and
  `fixedTraversal_aggrDerivation19_linked_sound_deterministic` from `Ix.Aggr.TreeOrder`.

## Matching circuit loosenesses mirrored from `MultiStark::Aggregation`

`FixedShapesSpec` and `FixedBindingPrim` faithfully refine the deployed Aiur program
(`MultiStark/MultiStark/Modules/Aggregation.lean`), including four unchecked edge cases that
callers establishing downstream semantic hooks (`FixedLeafProps`) must account for:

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
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Refine.Aggr.FixedTraversalRel

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI.P3.Wire (Key)
open Cryptix.CertiFRI.P3 (Digest)
open Ix.Cert.Aggr.Recursion (ByteNode)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Range (Collision64)
open Refine.Lenient (SampleBound)
open Refine.Aggr (wordsV)
open Refine.Aggr.B2M16
  (Addr64 RepAddr64 CheckEnvCtx64 ParseCheckEnvOut64 AllowedParams64
   allowedV64 allowedA64 b2m16Addr b2m16KeyDigest b2m16StmtDigest
   readAddr64 readOptAddr64 parseCheckEnv64)
open Refine.Aggr.FixedAllowed (params)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.Aggr.FixedChildBridge
  (LeafChildGates RecursiveChildGates of_leaf of_recursive)
open Refine.Aggr.FixedTraversal
  (StaticPolicy checkStaticPolicy checkStaticPolicy_spec SlotClosed align_bytes
   RangeClosed rangeRoot_collapse TreeSummary TreeSummaryValid TreeClosed extract_tree)
open Refine.Aggregation
  (FlatPairWitness StructuralPairWitness
   aggrLeafPreimage64 aggrNodePreimage64 aggrLeafHash64 aggrNodeHash64
   aggrCanonicalTreePreimages64 aggrTreeBytesLeaves64
   aggrCheckCanonicalTree64 aggrCheckCanonicalTree64_sound
   aggrCheckCanonicalTree64_val_eq_leaves
   aggrCheckOptionalTree64 aggrCheckOptionalTree64_sound
   aggrAssertUnion64 aggrAssertUnion64_sound aggrAssertAxiomsMerge64
   addr64ToAddress optAddr64Set)
open Refine.Aggr.FixedBindingPrim
  (ParseDynamicLinkOut64 ParseEvalAssumptionOut64 ParseEvalAssumedOut64
   parseBinding64 parseCatalog64 parseCheck64 parseDynamicLink64
   parseEvalAssumption64 parseEvalAssumed64 parseEvalDischargeOut64
   parseEvalDischargeOut64_isolation parseCheckEnv64_validator_mem
   aggrBindingClass64 aggrContextClass64 aggrCatalogPart64
   aggrExtractRemovedLeaf64 aggrExtractRemovedLeaf64_sound
   aggrAssertPackedAddrU64s64 aggrVerifyEqCheckRecord64
   aggrLinkedEntryPreimage64 aggrLinkedEntryAddr64 aggrAssertLinkedMerge64)
open Refine.Aggr.FixedPairRel
  (baOf preimagesToByteLists preimagesToByteLists_mem preimagesToByteLists_mono
   preimagesToByteLists_append NoZeroMerkleOn B2M16BindingOn b2m16BindingOn_of_noCollision64
   sameContextBase64_eq normOptTreeBytes64 normAxiomMergeBytes64 normLinkedMergeBytes64
   checkOptionalTree64_normOptTreeBytes64 assertAxiomsMerge64_norm assertLinkedMerge64_norm
   axiomMergePreimages64 axiomsMerge_sound_of_preimages
   pairFlatRel_witness pairStructuralRel_witness
   optEvalSet64 optLinkedSet64 HasEvalPreimageIn64
   AggrTreeDecoders64 AggrTreeCommitments64 AggrTreeWireStmts64
   canonicalAggrDecodersOn64 canonicalAggrDecodersOn64_commitments
   canonicalAggrDecodersOn64_wireStmts)
open AggregateSpec (PreimagesIn checkEnvModeOf)

/-! ## Section 1: Internal collision, parser, and catalog helpers -/

private theorem collision64_mono {xs ys : List ByteList} (hsub : xs ⊆ ys)
    (hc : Collision64 xs) : Collision64 ys := by
  obtain ⟨a, ha, b, hb, hne, hh⟩ := hc
  exact ⟨a, hsub ha, b, hsub hb, hne, hh⟩

private theorem mem_append_sub {α : Type _} {a b : List α} :
    a ⊆ a ++ b ∧ b ⊆ a ++ b :=
  ⟨fun _ h => List.mem_append_left b h, fun _ h => List.mem_append_right a h⟩

/-- Normalize the tree-byte argument of `aggrCatalogPart64` to `[]` on the `tag = 229` branch
(where `treeBytes` is ignored). -/
def normCatalogPartBytes64 (pre tree : List UInt8) : List UInt8 :=
  if (readU8 (ofBytes pre)).val == 229 then [] else tree

private theorem catalogPart64_norm {dg : Digest32Words} {pre tree : List UInt8}
    {L : List Addr64} (h : aggrCatalogPart64 dg (ofBytes pre) (ofBytes tree) = ⟨1, L, .nil⟩) :
    aggrCatalogPart64 dg (ofBytes pre) (ofBytes (normCatalogPartBytes64 pre tree)) = ⟨1, L, .nil⟩ := by
  unfold normCatalogPartBytes64
  split
  · rename_i h229
    unfold aggrCatalogPart64 at h ⊢; dsimp only at h ⊢
    simp only [h229, ↓reduceIte] at h ⊢
    exact h
  · exact h

private theorem parseCheckEnv64_ok_01 (s : ByteList) :
    (parseCheckEnv64 s).ok = 0 ∨ (parseCheckEnv64 s).ok = 1 := by
  unfold parseCheckEnv64; dsimp only
  split_ifs
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · cases readAddr64 (readU8 (readU8 (readU8 s).rest).rest).rest with
    | none => exact .inl rfl
    | some p1 =>
      rcases p1 with ⟨_, s4⟩; dsimp only
      cases readAddr64 s4 with
      | none => exact .inl rfl
      | some p2 =>
        rcases p2 with ⟨_, s5⟩; dsimp only
        cases readOptAddr64 s5 with
        | none => exact .inl rfl
        | some p3 =>
          rcases p3 with ⟨_, s6⟩; dsimp only
          cases readAddr64 s6 with
          | none => exact .inl rfl
          | some p4 =>
            rcases p4 with ⟨_, s7⟩; dsimp only
            cases readOptAddr64 s7 with
            | none => exact .inl rfl
            | some p5 =>
              rcases p5 with ⟨_, stop⟩
              cases stop with
              | nil => exact .inr rfl
              | cons _ _ => exact .inl rfl

private theorem parseCatalog64_ok_01 (s : ByteList) :
    (parseCatalog64 s).ok = 0 ∨ (parseCatalog64 s).ok = 1 := by
  unfold parseCatalog64; dsimp only
  split_ifs
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · cases readAddr64 (readU8 (readU8 (readU8 (readU8 s).rest).rest).rest).rest with
    | none => exact .inl rfl
    | some p1 =>
      rcases p1 with ⟨_, stop⟩
      cases stop with
      | nil => exact .inr rfl
      | cons _ _ => exact .inl rfl

private theorem parseEvalAssumed64_tag {s : ByteList} (h : (parseEvalAssumed64 s).ok = 1) :
    (parseEvalAssumed64 s).tag = 228 ∨ (parseEvalAssumed64 s).tag = 229 := by
  unfold parseEvalAssumed64 at h ⊢; dsimp only at h ⊢
  split at h; · cases h
  rename_i h1; rw [ite_eq_right h1]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_iff_eq, beq_eq_false_iff_ne, not_or] at h1
  have ht : (readU8 s).val = 228 ∨ (readU8 s).val = 229 := by
    by_contra hc; exact h1.2 (by omega)
  split at h; · cases h
  rename_i h2; rw [ite_eq_right h2]
  split at h; · cases h
  rename_i h3; rw [ite_eq_right h3]
  split at h; · cases h
  rename_i h4; rw [ite_eq_right h4]
  cases hr1 : readAddr64 (readU8 (readU8 (readU8 s).rest).rest).rest with
  | none => rw [hr1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨spec, s1⟩; rw [hr1] at h; dsimp only at h ⊢
    cases hr2 : readAddr64 s1 with
    | none => rw [hr2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨binding, s2⟩; rw [hr2] at h; dsimp only at h ⊢
      cases hr3 : readOptAddr64 s2 with
      | none => rw [hr3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨ax, s3⟩; rw [hr3] at h; dsimp only at h ⊢
        cases hr4 : readAddr64 s3 with
        | none => rw [hr4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨target, s4⟩; rw [hr4] at h; dsimp only at h ⊢
          cases hr5 : readOptAddr64 s4 with
          | none => rw [hr5] at h; cases h
          | some p5 =>
            rcases p5 with ⟨asm, s5⟩; rw [hr5] at h; dsimp only at h ⊢
            split at h
            · rename_i hc; rw [ite_eq_left hc]
              cases hr6 : readOptAddr64 s5 with
              | none => rw [hr6] at h; cases h
              | some p6 =>
                rcases p6 with ⟨evOpt, s6⟩; rw [hr6] at h
                cases evOpt with
                | none => cases h
                | some er =>
                  dsimp only at h ⊢
                  cases hr7 : readAddr64 s6 with
                  | none => rw [hr7] at h; cases h
                  | some p7 =>
                    rcases p7 with ⟨lnk, stop⟩; rw [hr7] at h
                    cases stop with
                    | cons _ _ => cases h
                    | nil => exact ht
            · rename_i hc; rw [ite_eq_right hc]
              cases hr6 : readAddr64 s5 with
              | none => rw [hr6] at h; cases h
              | some p6 =>
                rcases p6 with ⟨er, stop⟩; rw [hr6] at h
                cases stop with
                | cons _ _ => cases h
                | nil => exact ht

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
    (hread : read n = some step) (had : step.ad = b2m16KeyDigest blob) (hod : step.od = od)
    (hchildren : ∀ {blob' : List UInt8} {shape : Nat} {vAddr aAddr : SourceValue F}
      {m : Heap F} {calls : List (Call F)},
      blob'.length = 144 → b2m16KeyDigest blob = b2m16KeyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      RepAddr64 m (allowedV64 blob') vAddr → RepAddr64 m (allowedA64 blob') aAddr →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      (shape = 10 ∨ shape = 11) ∧
      (shape = 11 → ∀ j : Refine.Range.JoinNode,
        od = b2m16StmtDigest j.outBytes →
        FixedParent.Child kb (params blob) (b2m16KeyDigest blob) true (b2m16StmtDigest j.leftBytes) →
        FixedParent.Child kb (params blob) (b2m16KeyDigest blob) true (b2m16StmtDigest j.rightBytes) →
        (∀ nL : ByteNode,
          BoundClaim idxA nL (b2m16KeyDigest blob) (b2m16StmtDigest j.leftBytes) →
          nL.1 = vkA → RangeClosed (vkA := vkA) (toStepMap read) blob d nL (b2m16StmtDigest j.leftBytes)) ∧
        (∀ nR : ByteNode,
          BoundClaim idxA nR (b2m16KeyDigest blob) (b2m16StmtDigest j.rightBytes) →
          nR.1 = vkA → RangeClosed (vkA := vkA) (toStepMap read) blob d nR (b2m16StmtDigest j.rightBytes)))) :
    RangeClosed (vkA := vkA) (toStepMap read) blob (d + 1) n od :=
  FixedTraversal.rangeClosed_of_obs (vkA := vkA) (step := step.toNodeStep)
    (by simp [toStepMap, hread]) had hod (fun hlen hdig hlt hsub hv ha hfn heq =>
      hchildren hlen hdig hlt hsub hv ha hfn heq)

/-- Two closed child slots linked to an output preimage by a decoded preimage relation `Rel`. -/
def TwoSlotClosed (kb : ByteArray) (idxA : Nat) (vkA : ByteArray) (blob : List UInt8)
    (RecTarget : ByteNode → Digest32Words → Prop)
    (lb rb : Bool) (od : Digest32Words)
    (Rel : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
    SlotClosed kb idxA vkA blob RecTarget lb (b2m16KeyDigest l) ∧
    SlotClosed kb idxA vkA blob RecTarget rb (b2m16KeyDigest r) ∧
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
    ∃ step, read n = some step ∧ step.ad = b2m16KeyDigest blob ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (shape : Nat) (vAddr aAddr : SourceValue F)
      (m : Heap F) (calls : List (Call F)),
      blob'.length = 144 ∧ b2m16KeyDigest blob = b2m16KeyDigest blob' ∧
      shape < 19 ∧ calls ⊆ step.cs ∧
      RepAddr64 m (allowedV64 blob') vAddr ∧ RepAddr64 m (allowedA64 blob') aAddr ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob' (wordsV od))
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
          FixedRangeExecution.Result kb tbl (params blob) (b2m16KeyDigest blob) od 12 ∧
          (∀ bs : ByteList,
            FixedParent.Child kb (params blob) (b2m16KeyDigest blob) true (b2m16StmtDigest bs) →
            ∀ nSub : ByteNode,
              BoundClaim idxA nSub (b2m16KeyDigest blob) (b2m16StmtDigest bs) →
              nSub.1 = vkA →
              RangeClosed (vkA := vkA) (toStepMap read) blob d nSub (b2m16StmtDigest bs))
        | 13 => TwoSlotClosed kb idxA vkA blob next false false od FixedBindingPrim.DischargeBindingRel
        | 14 => TwoSlotClosed kb idxA vkA blob next true false od FixedBindingPrim.DischargeBindingRel
        | 15 => TwoSlotClosed kb idxA vkA blob next true true od FixedBindingPrim.CrossBindingRel
        | 16 => TwoSlotClosed kb idxA vkA blob next true true od FixedBindingPrim.CatalogJoinRel
        | 17 =>
          ∃ (o : List UInt8) (vkBytes claimBytes : ByteArray),
            od = b2m16KeyDigest o ∧ FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
            let pDL := parseDynamicLink64 (ofBytes o)
            match pDL.bridge with
            | .noBridge => True
            | .someBridge spec binding _ codec certConst =>
              aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
              ∃ (kind : Bool) (l : List UInt8),
                SlotClosed kb idxA vkA blob next kind (b2m16KeyDigest l) ∧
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
    (hread : read n = some step) (had : step.ad = b2m16KeyDigest blob) (hod : step.od = od)
    (hnotRange : ∀ {blob' : List UInt8} {shape : Nat} {vAddr aAddr : SourceValue F}
      {m : Heap F} {calls : List (Call F)},
      blob'.length = 144 → b2m16KeyDigest blob = b2m16KeyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      RepAddr64 m (allowedV64 blob') vAddr → RepAddr64 m (allowedA64 blob') aAddr →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 10 ∧ shape ≠ 11)
    (hrecWhole : ∀ {blob' : List UInt8} {shape : Nat} {vAddr aAddr : SourceValue F}
      {m : Heap F} {calls : List (Call F)},
      blob'.length = 144 → b2m16KeyDigest blob = b2m16KeyDigest blob' →
      shape < 19 → calls ⊆ step.cs →
      RepAddr64 m (allowedV64 blob') vAddr → RepAddr64 m (allowedA64 blob') aAddr →
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob → shape ≠ 12 →
      ∀ {cd : Digest32Words} {c : ByteNode},
        FixedParent.Child kb (params blob) (b2m16KeyDigest blob) true cd →
        BoundClaim idxA c (b2m16KeyDigest blob) cd → c.1 = vkA →
        TreeClosedRel read vkA blob d c cd)
    (hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : SourceValue F}
      {m : Heap F} {calls : List (Call F)},
      blob'.length = 144 → b2m16KeyDigest blob = b2m16KeyDigest blob' →
      calls ⊆ step.cs →
      RepAddr64 m (allowedV64 blob') vAddr → RepAddr64 m (allowedA64 blob') aAddr →
      ObsFn s.world (FixedEntry.name 12) (FixedEntry.args 12 vAddr aAddr blob' (wordsV od))
        m step.r step.t calls →
      blob' = blob →
      ∀ {bs : ByteList} {nSub : ByteNode},
        FixedParent.Child kb (params blob) (b2m16KeyDigest blob) true (b2m16StmtDigest bs) →
        BoundClaim idxA nSub (b2m16KeyDigest blob) (b2m16StmtDigest bs) → nSub.1 = vkA →
        RangeClosed (vkA := vkA) (toStepMap read) blob d nSub (b2m16StmtDigest bs)) :
    TreeClosedRel read vkA blob (d + 1) n od := by
  refine ⟨FixedTraversal.treeClosed_of_obs (vkA := vkA) (step := step.toNodeStep)
    (by simp [toStepMap, hread]) had hod
    (fun {_ _ _ _ _ _} hlen hdig hlt hsub hv ha hfn heq =>
      hnotRange hlen hdig hlt hsub hv ha hfn heq)
    (fun {_ _ _ _ _ _} hlen hdig hlt hsub hv ha hfn heq hne {_ _} hc hcl hk =>
      treeClosedRel_toTreeClosed (hrecWhole hlen hdig hlt hsub hv ha hfn heq hne hc hcl hk))
    (fun {_ _ _ _ _} hlen hdig hsub hv ha hfn heq {_ _} hc hcl hk =>
      hrecRange hlen hdig hsub hv ha hfn heq hc hcl hk), ?_⟩
  have hobs := step.obs
  rw [had, hod] at hobs
  obtain ⟨blob', hlen, hdig, -, -, shape, vAddr, aAddr, m, calls, hlt, hsub, hv, ha, -, hfn,
    -, hspec⟩ := hobs
  refine ⟨step, hread, had, hod, blob', shape, vAddr, aAddr, m, calls, hlen, hdig, hlt, hsub,
    hv, ha, hfn, ?_⟩
  intro heq
  subst blob'
  have hnr := hnotRange hlen hdig hlt hsub hv ha hfn rfl
  have mkSlot : ∀ (hne12 : shape ≠ 12) (recB : Bool) (cd : Digest32Words),
      FixedParent.Child kb (params blob) (b2m16KeyDigest blob) recB cd →
      SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) recB cd := by
    intro hne12 recB cd hc
    refine ⟨hc, fun hr c hcl hk => ?_⟩
    subst hr
    exact hrecWhole hlen hdig hlt hsub hv ha hfn rfl hne12 hc hcl hk
  have mkTwo : ∀ (hne12 : shape ≠ 12) {lb rb : Bool} {Rel},
      FixedShapesSpec.TwoChildSpec kb (params blob) (b2m16KeyDigest blob) od lb rb Rel →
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
  · exact ⟨hspec, fun bs hc nSub hcl hk => hrecRange hlen hdig hsub hv ha hfn rfl hc hcl hk⟩
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · exact mkTwo (by decide) hspec
  · obtain ⟨o, vkB, cb, ho, hext, hbr⟩ := hspec
    refine ⟨o, vkB, cb, ho, hext, ?_⟩
    dsimp only at hbr ⊢
    generalize (parseDynamicLink64 (ofBytes o)).bridge = br at hbr ⊢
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

/-- Linked-entry preimages (402-byte `0xE8 0x0F` entry plus 65-byte Merkle leaf preimage) hashed
during a Shape 18 Mode 3a step. -/
def linkedEntryPreimagesFor (r leafBytes : List UInt8) : List ByteArray :=
  let pDL := parseDynamicLink64 (ofBytes r)
  let pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
  match pDL.bridge with
  | .noBridge => []
  | .someBridge dlSpec dlBind tgtConst codec certConst =>
    [aggrLinkedEntryPreimage64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
       pLeaf.typ dlSpec dlBind,
     aggrLeafPreimage64 (aggrLinkedEntryAddr64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
       pLeaf.typ dlSpec dlBind)]

/-- Explicit inductive witness tree recovered from a collision-free 64-byte `B2M16` traversal
across all 19 aggregation shapes (with Shapes `10–11` assembled into `rangeRoot`). -/
inductive TreeRel : Digest32Words → Type where
  | ixvmLeaf (od : Digest32Words) (node : ByteNode) : TreeRel od
  | rangeRoot (od : Digest32Words) (node : ByteNode) : TreeRel od
  | wrap (recB : Bool) {od : Digest32Words} (sub : TreeRel od) : TreeRel od
  | pairFlat (lb rb : Bool) (l r o : List UInt8) (w : FlatPairWitness)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | pairStructural (lb rb : Bool) (l r o : List UInt8) (w : StructuralPairWitness)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | dischargeBinding (lb : Bool) (l r o : List UInt8)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | crossBinding (l r o bL bR tl tr to_ : List UInt8)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | catalogJoin (l r o tbL tbR tbO : List UInt8) (L R O : List Addr64)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | dynamicLinkNoBridge (o : List UInt8) (vkBytes claimBytes : ByteArray) :
      TreeRel (b2m16KeyDigest o)
  | dynamicLinkBridge (o : List UInt8) (vkBytes claimBytes : ByteArray)
      (kind : Bool) (bBytes : List UInt8) (tB : TreeRel (b2m16KeyDigest bBytes)) :
      TreeRel (b2m16KeyDigest o)
  | dischargeEvalMode2 (lb rb : Bool)
      (l r o tb0 tbOut leafBytes bb recBytes tl tr to_ : List UInt8)
      (E0 EOut : List Addr64)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)
  | dischargeEvalMode3a (lb : Bool)
      (l r o tb0 tbOut leafBytes pl ol : List UInt8)
      (E0 EOut : List Addr64)
      (tL : TreeRel (b2m16KeyDigest l)) (tR : TreeRel (b2m16KeyDigest r)) :
      TreeRel (b2m16KeyDigest o)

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

/-- Finite `ByteArray` preimage table covering all claim preimages and 65/129/402-byte Merkle
node/leaf/linked-entry preimages checked across `t`. -/
def TreeRel.preimages : ∀ {od : Digest32Words}, TreeRel od → List ByteArray
  | _, .ixvmLeaf _ _ => []
  | _, .rangeRoot _ _ => []
  | _, .wrap _ sub => sub.preimages
  | _, .pairFlat _ _ l r o w tL tR =>
    [baOf l, baOf r, baOf o] ++ w.preimages ++ tL.preimages ++ tR.preimages
  | _, .pairStructural _ _ l r o w tL tR =>
    [baOf l, baOf r, baOf o] ++
      w.preimages (parseCheckEnv64 (ofBytes l)) (parseCheckEnv64 (ofBytes r)) ++
      tL.preimages ++ tR.preimages
  | _, .dischargeBinding _ l r o tL tR =>
    [baOf l, baOf r, baOf o] ++ tL.preimages ++ tR.preimages
  | _, .crossBinding l r o _ _ tl tr to_ tL tR =>
    [baOf l, baOf r, baOf o,
      aggrNodePreimage64 (parseCheckEnv64 (ofBytes l)).root
        (parseCheckEnv64 (ofBytes r)).root] ++
      axiomMergePreimages64 tl tr to_ ++ tL.preimages ++ tR.preimages
  | _, .catalogJoin l r o tbL tbR tbO _ _ _ tL tR =>
    [baOf l, baOf r, baOf o] ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbL)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbR)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbO)) ++
      tL.preimages ++ tR.preimages
  | _, .dynamicLinkNoBridge o _ _ => [baOf o]
  | _, .dynamicLinkBridge o _ _ _ bBytes tB => [baOf o, baOf bBytes] ++ tB.preimages
  | _, .dischargeEvalMode2 _ _ l r o tb0 tbOut leafBytes _ _ tl tr to_ _ _ tL tR =>
    [baOf l, baOf r, baOf o, baOf leafBytes] ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tb0)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbOut)) ++
      axiomMergePreimages64 tl tr to_ ++ tL.preimages ++ tR.preimages
  | _, .dischargeEvalMode3a _ l r o tb0 tbOut leafBytes pl ol _ _ tL tR =>
    [baOf l, baOf r, baOf o, baOf leafBytes] ++
      linkedEntryPreimagesFor r leafBytes ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tb0)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbOut)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes pl)) ++
      aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes ol)) ++
      tL.preimages ++ tR.preimages

/-- Additional `ByteList` preimages hashed by `FixedBindingPrim` helpers (binding sections in
Shapes 15 and 18 Mode 2, `@Eq` constant records, and external Shape 17 verifying keys/claims). -/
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
def TreeRelValid (kb : ByteArray) (ixvmTbl : FlatIxvmTables) (ap : AllowedParams64)
    (ad : Digest32Words) : ∀ {od : Digest32Words}, TreeRel od → Prop
  | _, .ixvmLeaf od _ => FixedParent.Child kb ap ad false od
  | _, .rangeRoot od _ => FixedRangeExecution.Result kb ixvmTbl ap ad od 12
  | _, .wrap _ sub => TreeRelValid kb ixvmTbl ap ad sub
  | _, .pairFlat _ _ l r o w tL tR =>
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧ w.Valid pL pR pO ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .pairStructural _ _ l r o w tL tR =>
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧ w.Valid pL pR pO ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dischargeBinding _ l r o tL tR =>
    FixedBindingPrim.DischargeBindingRel l r o ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .crossBinding l r o bL bR tl tr to_ tL tR =>
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    let clsL := aggrContextClass64 pL.ctx (ofBytes bL)
    let clsR := aggrContextClass64 pR.ctx (ofBytes bR)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
    (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
    clsL.ok = 1 ∧ clsR.ok = 1 ∧ clsL.cls = clsR.cls ∧
    pL.ctx.spec = pO.ctx.spec ∧ pR.ctx.spec = pO.ctx.spec ∧
    pO.ctx.binding = clsL.cls ∧ pO.ctx.validator = 5 ∧
    aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1 ∧
    pL.root ≠ pR.root ∧ pO.root = aggrNodeHash64 pL.root pR.root ∧
    pL.assumptions = none ∧ pR.assumptions = none ∧ pO.assumptions = none ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .catalogJoin l r o tbL tbR tbO L R O tL tR =>
    (parseCatalog64 (ofBytes o)).ok = 1 ∧
    aggrCatalogPart64 (b2m16KeyDigest l) (ofBytes l) (ofBytes tbL) = ⟨1, L, .nil⟩ ∧
    aggrCatalogPart64 (b2m16KeyDigest r) (ofBytes r) (ofBytes tbR) = ⟨1, R, .nil⟩ ∧
    aggrCheckCanonicalTree64 (parseCatalog64 (ofBytes o)).members (ofBytes tbO) = ⟨1, O, .nil⟩ ∧
    aggrAssertUnion64 L R O = 1 ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dynamicLinkNoBridge o vkBytes claimBytes =>
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
    (parseDynamicLink64 (ofBytes o)).bridge = .noBridge
  | _, .dynamicLinkBridge o vkBytes claimBytes kind bBytes tB =>
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o ∧
    FixedParent.Child kb ap ad kind (b2m16KeyDigest bBytes) ∧
    (∃ spec binding tgt codec certConst,
      let pDL := parseDynamicLink64 (ofBytes o)
      pDL.bridge = .someBridge spec binding tgt codec certConst ∧
      aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
      FixedBindingPrim.BridgeCertRel spec binding certConst bBytes) ∧
    TreeRelValid kb ixvmTbl ap ad tB
  | _, .dischargeEvalMode2 _ _ l r o tb0 tbOut leafBytes bb recBytes tl tr to_ E0 EOut tL tR =>
    let p0 := parseEvalAssumed64 (ofBytes l)
    let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
    let rem := aggrExtractRemovedLeaf64 E0 EOut
    let pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
    let pC1 := parseCheck64 (ofBytes r)
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
    p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
    aggrCheckCanonicalTree64 p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
    aggrCheckOptionalTree64 pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
    rem.ok = 1 ∧
    b2m16Addr leafBytes = rem.removed ∧
    pLeaf.ok = 1 ∧
    p0.linked = none ∧ pOut.linkedOpt = none ∧
    pC1.ok = 1 ∧ pC1.ctx.validator = 3 ∧
    p0.ctx.spec = pC1.ctx.spec ∧ p0.ctx.binding = pC1.ctx.binding ∧
    pC1.assumptions = none ∧
    aggrVerifyEqCheckRecord64 pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs pLeaf.typ
      (ofBytes bb) (ofBytes recBytes) = 1 ∧
    aggrAssertAxiomsMerge64 p0.ctx.axioms pC1.ctx.axioms pOut.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1 ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR
  | _, .dischargeEvalMode3a _ l r o tb0 tbOut leafBytes pl ol E0 EOut tL tR =>
    let p0 := parseEvalAssumed64 (ofBytes l)
    let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
    let rem := aggrExtractRemovedLeaf64 E0 EOut
    let pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
    let pDL := parseDynamicLink64 (ofBytes r)
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
    p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
    aggrCheckCanonicalTree64 p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
    aggrCheckOptionalTree64 pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
    rem.ok = 1 ∧
    b2m16Addr leafBytes = rem.removed ∧
    pLeaf.ok = 1 ∧ pDL.ok = 1 ∧
    (∃ leafVk dlSpec dlBind tgtConst certConst leafEntry codec,
      pLeaf.circuit = .someCircuitRef leafVk leafEntry ∧
      pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst ∧
      pDL.vkDigest = leafVk ∧ pDL.entryIdx = leafEntry ∧
      dlSpec = p0.ctx.spec ∧ dlBind = p0.ctx.binding ∧
      codec = u64BytesOfU32 1 ∧
      aggrAssertPackedAddrU64s64 pDL.pubInputs pLeaf.lhs = 1 ∧
      aggrAssertPackedAddrU64s64 pDL.pubOutputs pLeaf.rhs = 1 ∧
      aggrAssertLinkedMerge64 p0.linked
        (some (aggrLinkedEntryAddr64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
          pLeaf.typ dlSpec dlBind))
        pOut.linkedOpt (ofBytes pl) (ofBytes ol) = 1 ∧
      p0.ctx.axioms = pOut.ctx.axioms) ∧
    TreeRelValid kb ixvmTbl ap ad tL ∧ TreeRelValid kb ixvmTbl ap ad tR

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
into `sum.hashed`, and `sum.base.hashed ⊆ sum.hashed`. -/
structure TreeSummaryValidRel (s : Source F) (kb vkA : ByteArray) (kA kV : Key)
    (idxA idxV : Nat) (blob : List UInt8) (sum : TreeSummaryRel s) : Prop where
  baseValid : TreeSummaryValid s kb vkA kA kV idxA idxV blob sum.base
  leavesValid : ∀ lf ∈ sum.leaves, LeafChildGates kA kV idxV kb lf.1 lf.2
  recNodesValid : ∀ rn ∈ sum.recNodes,
    ∃ od', RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) od' rn
  dynamicLinksValid : ∀ ex ∈ sum.dynamicLinks,
    FixedShapesSpec.DynamicLinkSpec kb (params blob) (b2m16KeyDigest blob) ex
  preimagesInHashed : preimagesToByteLists sum.preimages ⊆ sum.hashed
  baseHashedSub : sum.base.hashed ⊆ sum.hashed

/-- A `TreeSummaryValidRel` yields `B2M16BindingOn sum.preimages` directly from absence of a
`Refine.Range.Collision64 sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem TreeSummaryValidRel.b2m16BindingOn {s : Source F} {kb vkA : ByteArray} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s}
    (hv : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    B2M16BindingOn sum.preimages :=
  b2m16BindingOn_of_noCollision64 hv.preimagesInHashed nc hnoZero

private def RawOk (kb vkA : ByteArray) (ixvmTbl : FlatIxvmTables) (kA kV : Key)
    (idxA idxV : Nat) (blob : List UInt8) (od : Digest32Words)
    (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode))
    (recNodes : List ByteNode) (dynLinks : List Digest32Words) : Prop :=
  ∃ t : TreeRel od,
    TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t ∧
    t.leaves = leaves ∧
    (∀ lf ∈ leaves, LeafChildGates kA kV idxV kb lf.1 lf.2) ∧
    (∀ rn ∈ recNodes, ∃ od', RecursiveChildGates kA kV idxA vkA (b2m16KeyDigest blob) od' rn) ∧
    (∀ ex ∈ dynLinks, FixedShapesSpec.DynamicLinkSpec kb (params blob) (b2m16KeyDigest blob) ex) ∧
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
        (Collision64 hashed ∨
          RawOk kb vkA ixvmTbl kA kV idxA idxV blob od' hashed leaves recNodes dynLinks))
    (hslot : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) recB cd) :
    ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (Collision64 hashed ∨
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
        (Collision64 hashed ∨
          RawOk kb vkA ixvmTbl kA kV idxA idxV blob od' hashed leaves recNodes dynLinks))
    (hsL : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) lb cdL)
    (hsR : SlotClosed kb idxA vkA blob (TreeClosedRel read vkA blob d) rb cdR)
    (build : ∀ (tL : TreeRel cdL) (tR : TreeRel cdR),
      TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) tL →
      TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) tR →
      ∃ t : TreeRel od,
        TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t ∧
        t.leaves = tL.leaves ++ tR.leaves) :
    ∃ (hashed : List ByteList) (leaves : List (Digest32Words × ByteNode)) (recNodes : List ByteNode) (dynLinks : List Digest32Words) (traces : List (List (Call F))),
      (∀ cs ∈ traces, ∃ m st, read m = some st ∧ st.cs = cs) ∧
      (∃ st, read n = some st ∧ st.cs ∈ traces) ∧
      (Collision64 hashed ∨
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
      htrAll, hroot, .inl (collision64_mono mem_append_sub.1 hcL)⟩
  rcases resR with hcR | ⟨tR, hvR, hlR, hlfR, hrnR, hdlR, _, _⟩
  · exact ⟨hL ++ hR, lL ++ lR, rL ++ rR, dL ++ dR, step.cs :: (trL ++ trR),
      htrAll, hroot, .inl (collision64_mono mem_append_sub.2 hcR)⟩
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
      (Collision64 hashed ∨
        RawOk kb vkA ixvmTbl kA kV idxA idxV blob od hashed leaves recNodes dynLinks) := by
  induction d generalizing n od with
  | zero => exact False.elim hclosed
  | succ d ih =>
    obtain ⟨_, step, hread, -, -, blob', shape, vAddr, aAddr, m, calls, -, hdig, hlt, -, -, -, -,
      hbranch⟩ := hclosed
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
          (Collision64 hashed ∨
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
        set nAx := normAxiomMergeBytes64 (parseCheckEnv64 (ofBytes l)).ctx.axioms
          (parseCheckEnv64 (ofBytes r)).ctx.axioms tl tr to_
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.crossBinding l r o bL bR nAx.1 nAx.2.1 nAx.2.2 tL tR,
            ⟨okL, okR, okO, vL, vR, cL, cR, cEq, sL, sR, bEq, vO,
              assertAxiomsMerge64_norm hax, rNe, rO, aL, aR, aO, hvL, hvR⟩, rfl⟩
      · obtain ⟨l, r, o, rfl, hsL, hsR, okO, tbL, tbR, tbO, L, R, O, hpL, hpR, htO, hu⟩ := hb
        exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
          ⟨.catalogJoin l r o (normCatalogPartBytes64 l tbL) (normCatalogPartBytes64 r tbR)
              tbO L R O tL tR,
            ⟨okO, catalogPart64_norm hpL, catalogPart64_norm hpR, htO, hu, hvL, hvR⟩, rfl⟩
      · obtain ⟨o, vkB, cb, rfl, hext, hbr⟩ := hb
        dsimp only at hbr
        cases hbrEq : (parseDynamicLink64 (ofBytes o)).bridge with
        | noBridge =>
          have hspec : FixedShapesSpec.DynamicLinkSpec kb (params blob) (b2m16KeyDigest blob)
              (b2m16KeyDigest o) :=
            ⟨o, vkB, cb, rfl, hext, by simp [hbrEq]⟩
          refine ⟨preimagesToByteLists [baOf o] ++ [ofBytes vkB.data.toList, ofBytes cb.data.toList],
            [], [], [b2m16KeyDigest o], [step.cs],
            (fun cs h => by cases List.mem_singleton.mp h; exact ⟨n, step, hread, rfl⟩),
            ⟨step, hread, List.mem_cons_self⟩,
            .inr ⟨.dynamicLinkNoBridge o vkB cb, ⟨hext, hbrEq⟩, rfl,
              (fun _ h => by cases h), (fun _ h => by cases h),
              (fun ex h => by cases List.mem_singleton.mp h; exact hspec),
              mem_append_sub.1, mem_append_sub.2⟩⟩
        | someBridge spec binding tgt codec certConst =>
          rw [hbrEq] at hbr
          obtain ⟨har, kind, bBytes, hslot, hbrel⟩ := hbr
          have hspec : FixedShapesSpec.DynamicLinkSpec kb (params blob) (b2m16KeyDigest blob)
              (b2m16KeyDigest o) :=
            ⟨o, vkB, cb, rfl, hext, by
              simp only [hbrEq]
              exact ⟨har, kind, bBytes, hslot.1, hbrel⟩⟩
          obtain ⟨h0, l0, r0, d0, tr0, htr0, res0⟩ := extract_slot_rel P ih hslot
          have htrAll : ∀ cs ∈ step.cs :: tr0, ∃ m st, read m = some st ∧ st.cs = cs :=
            fun cs h => (List.mem_cons.mp h).elim (fun e => ⟨n, step, hread, e.symm⟩) (htr0 cs)
          have hroot : ∃ st, read n = some st ∧ st.cs ∈ step.cs :: tr0 :=
            ⟨step, hread, List.mem_cons_self⟩
          rcases res0 with hc | ⟨tB, hvB, hlB, hlfB, hrnB, hdlB, _, _⟩
          · exact ⟨h0, l0, r0, b2m16KeyDigest o :: d0, step.cs :: tr0, htrAll, hroot, .inl hc⟩
          · let t : TreeRel (b2m16KeyDigest o) := .dynamicLinkBridge o vkB cb kind bBytes tB
            refine ⟨h0 ++ preimagesToByteLists t.preimages ++ t.extraHashed,
              l0, r0, b2m16KeyDigest o :: d0, step.cs :: tr0, htrAll, hroot,
              .inr ⟨t, ⟨hext, hslot.1, ⟨spec, binding, tgt, codec, certConst, hbrEq, har, hbrel⟩, hvB⟩,
                hlB, hlfB, hrnB,
                (fun ex h => (List.mem_cons.mp h).elim (fun e => e ▸ hspec) (hdlB ex)),
                fun x hx => List.mem_append_left _ (List.mem_append_right _ hx),
                fun x hx => List.mem_append_right _ hx⟩⟩
      · obtain ⟨lb, rb, l, r, o, rfl, hsL, hsR,
          ok0, okO, eSp, eBn, eTgt, eAsm, tb0, tbOut, leafBytes, E0, EOut,
          h0, hO, hrem, hpre, okLeaf, hmode⟩ := hb
        set p0 := parseEvalAssumed64 (ofBytes l)
        set pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
        rcases hmode with hm2 | hm3
        · obtain ⟨hl0, hlO, okC1, vC1, sC1, bC1, aC1, ⟨bb, recB, heqRec⟩, ⟨tl, tr, to_, hax⟩⟩ := hm2
          set nAx := normAxiomMergeBytes64 p0.ctx.axioms (parseCheck64 (ofBytes r)).ctx.axioms
            tl tr to_
          exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
            ⟨.dischargeEvalMode2 lb rb l r o tb0 (normOptTreeBytes64 pOut.evalOpt tbOut) leafBytes
                bb recB nAx.1 nAx.2.1 nAx.2.2 E0 EOut tL tR,
              ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, checkOptionalTree64_normOptTreeBytes64 hO,
                hrem, hpre, okLeaf, hl0, hlO, okC1, vC1, sC1, bC1, aC1, heqRec,
                assertAxiomsMerge64_norm hax, hvL, hvR⟩, rfl⟩
        · obtain ⟨rfl, okDL, leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
            hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout, ⟨pl, ol, hlm⟩, haxEq⟩ := hm3
          set pDL := parseDynamicLink64 (ofBytes r)
          set pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
          set eAddr := aggrLinkedEntryAddr64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
            pLeaf.typ dlSpec dlBind
          set nLm := normLinkedMergeBytes64 p0.linked eAddr pl ol
          exact raw_binary P hread ih hsL hsR fun tL tR hvL hvR =>
            ⟨.dischargeEvalMode3a lb l r o tb0 (normOptTreeBytes64 pOut.evalOpt tbOut) leafBytes
                nLm.1 nLm.2 E0 EOut tL tR,
              ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, checkOptionalTree64_normOptTreeBytes64 hO,
                hrem, hpre, okLeaf, okDL,
                ⟨leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
                  hcirc, hbr, hvk, hent, hsp, hbn, hcod, hin, hout,
                  assertLinkedMerge64_norm hlm, haxEq⟩, hvL, hvR⟩, rfl⟩

/-- **Main 19-shape relation-preserving rooted extraction.**
From `StaticPolicyRel` (carrying `FixedShapesSpec.check s = true`) and a depth-bounded
`TreeClosedRel` witness at `(n, od)`, recovers a `TreeSummaryRel` whose traces all originate in
`read` and include the root's trace, reusing `FixedTraversal.extract_tree` via
`observed_implies_rangeExecution`. Either there is an explicit `Refine.Range.Collision64 sum.hashed`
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
      (Collision64 sum.hashed ∨
        (TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum ∧
          ∃ t : TreeRel od,
            TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t ∧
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
      htrAll, hrootAll, .inl (collision64_mono mem_append_sub.1 hcBase)⟩
  rcases hres with hcRel | ⟨t, hvt, htl, hlf, hrn, hdl, hpreSub, _⟩
  · exact ⟨⟨base, base.hashed ++ hashed, [], leaves, recNodes, dynLinks, base.traces ++ traces⟩,
      htrAll, hrootAll, .inl (collision64_mono mem_append_sub.2 hcRel)⟩
  refine ⟨⟨base, base.hashed ++ hashed, t.preimages, leaves, recNodes, dynLinks,
      base.traces ++ traces⟩,
    htrAll, hrootAll, .inr ⟨?_, t, hvt, rfl, htl⟩⟩
  exact
    { baseValid := hvBase
      leavesValid := hlf
      recNodesValid := hrn
      dynamicLinksValid := hdl
      preimagesInHashed := fun x hx => List.mem_append_right _ (hpreSub hx)
      baseHashedSub := mem_append_sub.1 }

/-! ## Section 5: Per-shape semantic corollaries (Shapes 2–9, 13–16, 18) -/

theorem TreeRelValid.pairFlat_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {lb rb : Bool} {l r o : List UInt8}
    {w : FlatPairWitness} {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.pairFlat lb rb l r o w tL tR)) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 :=
  FixedShapesSpec.pairFlatRel_refuses_10_11
    (FixedPairRel.pairFlatRel_of_witness hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)

theorem TreeRelValid.pairStructural_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {lb rb : Bool} {l r o : List UInt8}
    {w : StructuralPairWitness} {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.pairStructural lb rb l r o w tL tR)) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 :=
  FixedShapesSpec.pairStructuralRel_refuses_10_11
    (FixedPairRel.pairStructuralRel_of_witness hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)

theorem TreeRelValid.dischargeBinding_refuses_10_11 {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {lb : Bool} {l r o : List UInt8}
    {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.dischargeBinding lb l r o tL tR)) :
    (parseCheckEnv64 (ofBytes l)).ctx.validator = 4 ∧
    (parseCheckEnv64 (ofBytes o)).ctx.validator = 3 ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 10 ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 11 :=
  FixedShapesSpec.dischargeBindingRel_refuses_10_11 hv.1

theorem TreeRelValid.crossBinding_validators {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {l r o bL bR tl tr to_ : List UInt8}
    {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.crossBinding l r o bL bR tl tr to_ tL tR)) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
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
    {ap : AllowedParams64} {ad : Digest32Words} {l r o tbL tbR tbO : List UInt8}
    {L R O : List Addr64} {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad (.catalogJoin l r o tbL tbR tbO L R O tL tR)) :
    ∀ x, x ∈ O ↔ x ∈ L ∨ x ∈ R :=
  aggrAssertUnion64_sound hv.2.2.2.2.1

theorem TreeRelValid.dischargeEvalMode2_rel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {lb rb : Bool}
    {l r o tb0 tbOut leafBytes bb recBytes tl tr to_ : List UInt8}
    {E0 EOut : List Addr64} {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
    (hv : TreeRelValid kb ixvmTbl ap ad
      (.dischargeEvalMode2 lb rb l r o tb0 tbOut leafBytes bb recBytes tl tr to_ E0 EOut tL tR)) :
    FixedBindingPrim.DischargeEvalRel rb l r o := by
  obtain ⟨ok0, okO, eSp, eBn, eTgt, eAsm, h0, hO, hrem, hpre, okLeaf,
    hl0, hlO, okC1, vC1, sC1, bC1, aC1, heqRec, hax, _, _⟩ := hv
  exact ⟨ok0, okO, eSp, eBn, eTgt, eAsm, tb0, tbOut, leafBytes, E0, EOut,
    h0, hO, hrem, hpre, okLeaf, .inl ⟨hl0, hlO, okC1, vC1, sC1, bC1, aC1,
      ⟨bb, recBytes, heqRec⟩, ⟨tl, tr, to_, hax⟩⟩⟩

theorem TreeRelValid.dischargeEvalMode3a_rel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {lb : Bool}
    {l r o tb0 tbOut leafBytes pl ol : List UInt8}
    {E0 EOut : List Addr64} {tL : TreeRel (b2m16KeyDigest l)} {tR : TreeRel (b2m16KeyDigest r)}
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

/-! ## Section 6: `JoinTree`, `InorderDischarged`, `InorderDischargedAx`, `InorderDischargedFull`, and cut composition -/

/-- Subject address set extracted from a decoded `AggrNodeStmt`. -/
def stmtSubjects (dec : AggrTreeDecoders64) (od : Digest32Words) : _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ S _ _ _ _ => S
  | _ => fun _ => False

/-- Typing-assumption address set extracted from a decoded `AggrNodeStmt`. -/
def stmtAssumptions (dec : AggrTreeDecoders64) (od : Digest32Words) : _root_.Address → Prop :=
  match dec.stmtOfDigest od with
  | .checkEnv _ _ A _ _ _ => A
  | _ => fun _ => False

/-- User-axiom address set extracted from a decoded `AggrNodeStmt`. -/
def stmtAxioms (dec : AggrTreeDecoders64) (od : Digest32Words) : _root_.Address → Prop :=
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
`@Eq` `Claim.check` leaf and is handled by `IsCheckEnvAxWithEqTree` / `AggrDerivation19`). -/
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

private theorem stmt_checkEnv_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (stmts : AggrTreeWireStmts64 preTbl dec) {bs : List UInt8}
    (hok : (parseCheckEnv64 (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := parseCheckEnv64 (ofBytes bs)
    stmtSubjects dec (b2m16KeyDigest bs) = dec.addrSet p.root ∧
    stmtAssumptions dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.assumptions ∧
    stmtAxioms dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_checkEnv hok hm
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_evalAssumed_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (stmts : AggrTreeWireStmts64 preTbl dec) {bs : List UInt8}
    (hok : (parseEvalAssumed64 (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := parseEvalAssumed64 (ofBytes bs)
    stmtSubjects dec (b2m16KeyDigest bs) = dec.evalTargetSet p.tag p.target ∧
    stmtAssumptions dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.assumptions ∧
    stmtAxioms dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_evalAssumed hok hm
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_evalDischargeOut_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (stmts : AggrTreeWireStmts64 preTbl dec) {bs : List UInt8} {t c0 : Nat}
    (ht : t = 228 ∨ t = 229)
    (hok : (parseEvalDischargeOut64 (ofBytes bs) t c0).ok = 1) (hm : baOf bs ∈ preTbl) :
    let p := parseEvalDischargeOut64 (ofBytes bs) t c0
    stmtSubjects dec (b2m16KeyDigest bs) = dec.evalTargetSet t p.target ∧
    stmtAssumptions dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.assumptions ∧
    stmtAxioms dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet p.ctx.axioms := by
  have hs := stmts.stmt_evalDischargeOut ht hok hm
  simp only [stmtSubjects, stmtAssumptions, stmtAxioms, hs, and_self]

private theorem stmt_check_axioms_eq {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (stmts : AggrTreeWireStmts64 preTbl dec) {bs : List UInt8}
    (hok : (parseCheck64 (ofBytes bs)).ok = 1) (hm : baOf bs ∈ preTbl) :
    stmtAxioms dec (b2m16KeyDigest bs) = optAddr64Set dec.addrSet (parseCheck64 (ofBytes bs)).ctx.axioms := by
  have hs := stmts.stmt_check hok hm
  simp only [stmtAxioms, hs]

/-- Left-to-right semantic leaves across `checkEnv`, `bindingAux` (right children of
`dischargeBinding`, Shapes `13–14`), and `eqCheckAux` (right children of `dischargeEvalMode2`,
Shape `18` Mode 2). -/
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
`dischargeEvalMode3a`). -/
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
`CheckEnv`-joinable `TreeRel` under witness-local `AggrTreeCommitments64` and
`AggrTreeWireStmts64`. -/
def TreeRel.toJoinTree {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {ap : AllowedParams64}
    {ad : Digest32Words} {preTbl : List ByteArray} (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec) :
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
            (w.preimages (parseCheckEnv64 (ofBytes l)) (parseCheckEnv64 (ofBytes r))) preTbl :=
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
        have mnd : aggrNodePreimage64 (parseCheckEnv64 (ofBytes l)).root
            (parseCheckEnv64 (ofBytes r)).root ∈ preTbl :=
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
        obtain ⟨sO, _, _⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO
          (hsub _ (by simp [TreeRel.preimages]))
        rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by
        obtain ⟨ok0, okO, _, _, _, eAsm, _⟩ := hv
        obtain ⟨_, aL, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨_, aO, _⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO
          (hsub _ (by simp [TreeRel.preimages]))
        rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (tL.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hceL)
  | _, .dischargeEvalMode3a _ l _ o _ _ _ _ _ _ _ tL _, hv, hsub, hceL =>
    .wrap
      (by
        obtain ⟨ok0, okO, _, _, eTgt, _⟩ := hv
        obtain ⟨sL, _, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨sO, _, _⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO
          (hsub _ (by simp [TreeRel.preimages]))
        rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by
        obtain ⟨ok0, okO, _, _, _, eAsm, _⟩ := hv
        obtain ⟨_, aL, _⟩ := stmt_evalAssumed_eq stmts ok0 (hsub _ (by simp [TreeRel.preimages]))
        obtain ⟨_, aO, _⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO
          (hsub _ (by simp [TreeRel.preimages]))
        rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (tL.toJoinTree dec com stmts hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hceL)

/-- The in-order leaves of `t.toJoinTree` are literally `t.checkEnvLeaves`. -/
theorem TreeRel.toJoinTree_leaves {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec) :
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
theorem TreeRel.inorderDischarged {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec)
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
theorem TreeRel.inorderDischargedAx {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec) :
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
        (w.preimages (parseCheckEnv64 (ofBytes l)) (parseCheckEnv64 (ofBytes r))) preTbl :=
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
    have hax : (parseCheckEnv64 (ofBytes o)).ctx.axioms =
        (parseCheckEnv64 (ofBytes l)).ctx.axioms := by simp [hctx]
    simpa only [TreeRel.checkEnvLeaves, sL, aL, xL, sO, aO, xO, hrt, hasm, hax] using ih
  | _, .crossBinding l r o _ _ tl tr to_ tL tR, hv, hsub, hce => by
    obtain ⟨hceL, hceR⟩ := hce
    obtain ⟨okL, okR, okO, _, _, _, _, _, _, _, _, _, haxOk, _, hrtO, haL, haR, haO, hvL, hvR⟩ := hv
    have ml : baOf l ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mr : baOf r ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mo : baOf o ∈ preTbl := hsub _ (by simp [TreeRel.preimages])
    have mnd : aggrNodePreimage64 (parseCheckEnv64 (ofBytes l)).root
        (parseCheckEnv64 (ofBytes r)).root ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages])
    have maxP : PreimagesIn (axiomMergePreimages64 tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical maxP haxOk
    have hJ : _root_.Aggr.JoinRel
        (stmtSubjects dec (b2m16KeyDigest l)) (stmtAssumptions dec (b2m16KeyDigest l))
        (stmtSubjects dec (b2m16KeyDigest r)) (stmtAssumptions dec (b2m16KeyDigest r))
        (stmtSubjects dec (b2m16KeyDigest o)) (stmtAssumptions dec (b2m16KeyDigest o)) := by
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
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO mo
    have ih := tL.inorderDischargedAx dec com stmts hvL msL hceL
    simpa only [TreeRel.checkEnvLeaves, sL, aL, xL, sO, aO, xO, eTgt, eAsm, haxEq] using ih

/-- Build a `_root_.Aggr.JoinTree` using `canonicalAggrDecodersOn64 sum.preimages` directly from
a valid `TreeSummaryRel`, a rooted `TreeRel`, `¬ Collision64 sum.hashed`, and
`NoZeroMerkleOn sum.preimages` (no external decoder hypothesis). -/
def fixedTraversal_checkEnv_joinTree {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s}
    {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    _root_.Aggr.JoinTree
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      (stmtSubjects dec od) (stmtAssumptions dec od) :=
  let hB := hvSum.b2m16BindingOn nc hnoZero
  t.toJoinTree (canonicalAggrDecodersOn64 sum.preimages)
    (canonicalAggrDecodersOn64_commitments hB) (canonicalAggrDecodersOn64_wireStmts hB)
    hvt hpre hce

/-- Tree-order in-order assumption discharge for a valid `CheckEnv`-joinable `TreeRel` under
`¬ Collision64 sum.hashed` and `NoZeroMerkleOn sum.preimages`, with no global `WellFounded Dep`. -/
theorem fixedTraversal_checkEnv_inorder_discharged {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    t.checkEnvLeaves ≠ [] ∧
    _root_.Aggr.InorderDischarged
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      t.checkEnvLeaves (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.b2m16BindingOn nc hnoZero
  let dec := canonicalAggrDecodersOn64 sum.preimages
  have hlf := t.toJoinTree_leaves dec (canonicalAggrDecodersOn64_commitments hB)
    (canonicalAggrDecodersOn64_wireStmts hB) hvt hpre hce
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Holds (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    Holds (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.b2m16BindingOn nc hnoZero
  let dec := canonicalAggrDecodersOn64 sum.preimages
  let jt := fixedTraversal_checkEnv_joinTree hvSum t hvt hpre hce nc hnoZero
  have hlf : jt.leaves = t.checkEnvLeaves :=
    t.toJoinTree_leaves dec (canonicalAggrDecodersOn64_commitments hB)
      (canonicalAggrDecodersOn64_wireStmts hB) hvt hpre hce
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hEmpty : ∀ x, ¬ stmtAssumptions (canonicalAggrDecodersOn64 sum.preimages) od x)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Holds (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    Holds (stmtSubjects (canonicalAggrDecodersOn64 sum.preimages) od) (fun _ => False) :=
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hax : IsCheckEnvAxTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Holds (stmtAxioms dec lf.1) (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    Holds (stmtAxioms dec od) (stmtSubjects dec od) (stmtAssumptions dec od) := by
  have hB := hvSum.b2m16BindingOn nc hnoZero
  exact _root_.Aggr.cut_compose_ax_of_inorder (Holds := Holds) hMonoAx hMono hCut hEmptyHolds
    (t.inorderDischargedAx (canonicalAggrDecodersOn64 sum.preimages)
      (canonicalAggrDecodersOn64_commitments hB) (canonicalAggrDecodersOn64_wireStmts hB)
      hvt hpre hax)
    hLeaves

/-- Full semantic-leaf in-order discharge (`_root_.Aggr.InorderDischargedFull`) across Shapes
`0–9`, `12`, `13–14` (`dischargeBinding`), `15` (`crossBinding`), and `18` (`dischargeEvalMode2`
& `dischargeEvalMode3a`), tracking `checkEnv`, `bindingAux`, and `eqCheckAux` leaves together with
exact `A7` axiom union over `checkEnv | eqCheckAux`. -/
theorem TreeRel.inorderDischargedFull {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec)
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
        (w.preimages (parseCheckEnv64 (ofBytes l)) (parseCheckEnv64 (ofBytes r))) preTbl :=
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
    have hax : (parseCheckEnv64 (ofBytes o)).ctx.axioms =
        (parseCheckEnv64 (ofBytes l)).ctx.axioms := by simp [hctx]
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
    have mnd : aggrNodePreimage64 (parseCheckEnv64 (ofBytes l)).root
        (parseCheckEnv64 (ofBytes r)).root ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages])
    have maxP : PreimagesIn (axiomMergePreimages64 tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_checkEnv_eq stmts okL ml
    obtain ⟨sR, aR, xR⟩ := stmt_checkEnv_eq stmts okR mr
    obtain ⟨sO, aO, xO⟩ := stmt_checkEnv_eq stmts okO mo
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical maxP haxOk
    have hJ : _root_.Aggr.JoinRel
        (stmtSubjects dec (b2m16KeyDigest l)) (stmtAssumptions dec (b2m16KeyDigest l))
        (stmtSubjects dec (b2m16KeyDigest r)) (stmtAssumptions dec (b2m16KeyDigest r))
        (stmtSubjects dec (b2m16KeyDigest o)) (stmtAssumptions dec (b2m16KeyDigest o)) := by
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
    have maxP : PreimagesIn (axiomMergePreimages64 tl tr to_) preTbl :=
      fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msL : PreimagesIn tL.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    have msR : PreimagesIn tR.preimages preTbl := fun x hx => hsub x (by simp [TreeRel.preimages, hx])
    obtain ⟨sL, aL, xL⟩ := stmt_evalAssumed_eq stmts ok0 ml
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO mo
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
    obtain ⟨sO, aO, xO⟩ := stmt_evalDischargeOut_eq stmts (parseEvalAssumed64_tag ok0) okO mo
    exact (tL.inorderDischargedFull dec com stmts bindingOk eqOk hvL msL hceL
      (fun lf h => hB lf (List.mem_append_left _ h))
      (fun lf h => hE lf (List.mem_append_left _ h))).congr
      (by rw [sL, sO, eTgt]; exact fun _ => Iff.rfl)
      (by rw [aL, aO, eAsm]; exact fun _ => Iff.rfl)
      (by rw [xL, xO, haxEq]; exact fun _ => Iff.rfl)

/-- Full tree-order in-order assumption discharge, auxiliary binding/eq-check leaf tracking, and
exact `A7` axiom union across Shapes `0–9`, `12`, `13–14`, `15`, and `18` (both Mode 2 and
Mode 3a) under `¬ Collision64 sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem fixedTraversal_checkEnv_inorder_discharged_full {s : Source F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hax : IsCheckEnvAxWithEqTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    _root_.Aggr.InorderDischargedFull
      (fun lf : Digest32Words × ByteNode => stmtSubjects dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAssumptions dec lf.1)
      (fun lf : Digest32Words × ByteNode => stmtAxioms dec lf.1)
      (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
      (fun lf => LeafChildGates kA kV idxV kb lf.1 lf.2)
      t.allSemanticLeaves
      (stmtSubjects dec od) (stmtAssumptions dec od) (stmtAxioms dec od) :=
  let hB := hvSum.b2m16BindingOn nc hnoZero
  t.inorderDischargedFull (canonicalAggrDecodersOn64 sum.preimages)
    (canonicalAggrDecodersOn64_commitments hB) (canonicalAggrDecodersOn64_wireStmts hB)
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hax : IsCheckEnvAxWithEqTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Holds (stmtAxioms dec lf.1) (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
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

/-- Semantic instance type matching `AggrTreeDecoders64`. -/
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
64-byte `TreeRel` into `_root_.Aggr.AggrDerivation19`. -/
structure FixedLeafProps (sem : AggrSem) (kb : ByteArray) (kA kV : Key) (idxV : Nat)
    (preTbl : List ByteArray) (dec : AggrTreeDecoders64) : Prop where
  leaf_sound : ∀ {od : Digest32Words} {node : ByteNode},
    LeafChildGates kA kV idxV kb od node →
    AggregateSpec.IxvmLeafFact sem (dec.stmtOfDigest od)
  bindingClass_sound : ∀ {binding : Addr64} {bindingBytes : ByteList},
    (aggrBindingClass64 binding bindingBytes).ok = 1 →
    sem.LiteralClassOf (addr64ToAddress binding)
      (addr64ToAddress (aggrBindingClass64 binding bindingBytes).cls)
  dynLink_valid : ∀ {vkBytes claimBytes : ByteArray} {o : List UInt8},
    FixedBindingPrim.DynamicLinkExtRel vkBytes claimBytes o →
    (let pDL := parseDynamicLink64 (ofBytes o)
     match pDL.bridge with
     | .noBridge => True
     | .someBridge spec binding _ codec certConst =>
       aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
       ∃ bBytes : List UInt8,
         FixedBindingPrim.BridgeCertRel spec binding certConst bBytes ∧
         _root_.Aggr.AggrNodeHolds sem (dec.stmtOfDigest (b2m16KeyDigest bBytes))) →
    sem.DynamicLinkValid (dec.dynLinkOf (parseDynamicLink64 (ofBytes o)))
  eqCheck_to_evalValid : ∀ {binding constAddr remLeaf : Addr64}
    {Ax : _root_.Address → Prop} {leafBytes : List UInt8} {bindBytes recBytes : ByteList},
    let pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
    baOf leafBytes ∈ preTbl →
    b2m16Addr leafBytes = remLeaf →
    pLeaf.ok = 1 →
    aggrVerifyEqCheckRecord64 constAddr binding pLeaf.lhs pLeaf.rhs pLeaf.typ
      bindBytes recBytes = 1 →
    sem.Checked (addr64ToAddress binding) Ax (fun _ => False) (fun _ => False)
      (addr64ToAddress constAddr) →
    sem.EvalValid (addr64ToAddress binding) Ax (dec.evalLeafOf remLeaf)
  linkedRecords_sound : ∀ {p0 : ParseEvalAssumedOut64} {pDL : ParseDynamicLinkOut64}
    {pLeaf : ParseEvalAssumptionOut64}
    {remLeaf dlSpec dlBind tgtConst certConst leafVk : Addr64}
    {codec leafEntry : U64Bytes} {leafBytes : List UInt8},
    baOf leafBytes ∈ preTbl →
    aggrLinkedEntryPreimage64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind ∈ preTbl →
    b2m16Addr leafBytes = remLeaf →
    parseEvalAssumption64 (ofBytes leafBytes) = pLeaf →
    pLeaf.ok = 1 →
    pLeaf.circuit = .someCircuitRef leafVk leafEntry →
    pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst →
    pDL.vkDigest = leafVk →
    pDL.entryIdx = leafEntry →
    dlSpec = p0.ctx.spec →
    dlBind = p0.ctx.binding →
    codec = u64BytesOfU32 1 →
    aggrAssertPackedAddrU64s64 pDL.pubInputs pLeaf.lhs = 1 →
    aggrAssertPackedAddrU64s64 pDL.pubOutputs pLeaf.rhs = 1 →
    sem.LinkedRecords (dec.dynLinkOf pDL) (addr64ToAddress p0.ctx.binding)
      (dec.evalLeafOf remLeaf)
      (dec.linkedEntryOf (aggrLinkedEntryAddr64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind))

/-- Witness-table coverage of every `0xE8 0x0E` 64-byte `EvalAssumption` leaf in any Shape 18
node's input `evalAssumptions` tree. Trivially `True` for trees containing no Shape 18 node. -/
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
    (∀ d ∈ E0, HasEvalPreimageIn64 preTbl d) ∧
    tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ E0 _ tL tR =>
    (∀ d ∈ E0, HasEvalPreimageIn64 preTbl d) ∧
    tL.EvalPreimagesIn preTbl ∧ tR.EvalPreimagesIn preTbl

private theorem deriv19_of_leafFact {sem : AggrSem} {batchClaim : BatchClaimTy} {stmt}
    (hf : AggregateSpec.IxvmLeafFact sem stmt) :
    _root_.Aggr.AggrDerivation19 sem batchClaim stmt := by
  cases hf with
  | checkEnv hL => exact .leaf hL
  | bindingLeaf hB => exact .bindingLeaf hB
  | evalDischargerLeaf hE => exact .evalDischargerLeaf hE

private theorem linkedMerge64_some_sound {preTbl : List ByteArray}
    {L : Addr64 → (Ix.DynamicLink.LinkedCircuitEntry → Prop)}
    {entryOf : Addr64 → Ix.DynamicLink.LinkedCircuitEntry}
    (hLeaf : ∀ e x, aggrLeafPreimage64 e ∈ preTbl → (L (aggrLeafHash64 e) x ↔ x = entryOf e))
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) preTbl →
      ∀ x, L r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, entryOf d = x)
    {prev out : Option Addr64} {e : Addr64} {pt ot : ByteList}
    (heLeaf : aggrLeafPreimage64 e ∈ preTbl)
    (hPt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 pt)) preTbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 ot)) preTbl)
    (hok : aggrAssertLinkedMerge64 prev (some e) out pt ot = 1) :
    _root_.Aggr.LinkedMergeRel (optLinkedSet64 L prev) (entryOf e) (optLinkedSet64 L out) := by
  unfold aggrAssertLinkedMerge64 at hok
  cases out with
  | none => cases hok
  | some outRoot =>
    dsimp only at hok
    cases prev with
    | none =>
      split_ifs at hok with heq
      subst heq
      intro x; simp [optLinkedSet64, hLeaf e x heLeaf]
    | some prevRoot =>
      dsimp only at hok
      by_cases hps : prevRoot = aggrLeafHash64 e
      · simp only [hps, ↓reduceIte] at hok
        split_ifs at hok with hp2
        subst hps hp2
        intro x; simp [optLinkedSet64, hLeaf e x heLeaf]
      · simp only [hps, ↓reduceIte] at hok
        split at hok
        · rename_i hts
          simp only [Bool.and_eq_true, beq_iff_eq] at hts
          obtain ⟨hpt, hot⟩ := hts
          have hun := aggrAssertUnion64_sound hok
          have hcP := hCan hpt (by rw [aggrCheckCanonicalTree64_val_eq_leaves hpt]; exact hPt)
          have hcO := hCan hot (by rw [aggrCheckCanonicalTree64_val_eq_leaves hot]; exact hOt)
          intro x
          simp only [optLinkedSet64, hcP, hcO]
          constructor
          · rintro ⟨d, hd, rfl⟩
            rcases (hun d).mp hd with hdp | hde
            · exact .inl ⟨d, hdp, rfl⟩
            · simp only [List.mem_singleton] at hde
              subst hde; exact .inr rfl
          · rintro (⟨d, hdp, rfl⟩ | rfl)
            · exact ⟨d, (hun d).mpr (.inl hdp), rfl⟩
            · exact ⟨e, (hun e).mpr (.inr List.mem_cons_self), rfl⟩
        · cases hok

private theorem evalRemoveRel64_decoded {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (com : AggrTreeCommitments64 preTbl dec)
    {r0 : Addr64} {rOut : Option Addr64} {tb0 tbOut : List UInt8} {E0 EOut : List Addr64}
    (h0 : aggrCheckCanonicalTree64 r0 (ofBytes tb0) = ⟨1, E0, .nil⟩)
    (hO : aggrCheckOptionalTree64 rOut (ofBytes tbOut) = ⟨1, EOut, .nil⟩)
    (hrem : (aggrExtractRemovedLeaf64 E0 EOut).ok = 1)
    (hp0 : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tb0))) preTbl)
    (hpO : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tbOut))) preTbl)
    (hEvalPre : ∀ d ∈ E0, HasEvalPreimageIn64 preTbl d) :
    _root_.Aggr.EvalRemoveRel (dec.evalSet r0) (optEvalSet64 dec.evalSet rOut)
      (dec.evalLeafOf (aggrExtractRemovedLeaf64 E0 EOut).removed) := by
  have hok0 : (aggrCheckCanonicalTree64 r0 (ofBytes tb0)).ok = 1 := by rw [h0]
  have cs0 := aggrCheckCanonicalTree64_sound hok0
  rw [h0] at cs0
  have hokO : (aggrCheckOptionalTree64 rOut (ofBytes tbOut)).ok = 1 := by rw [hO]
  have csO := aggrCheckOptionalTree64_sound hokO
  rw [hO] at csO
  have hR := aggrExtractRemovedLeaf64_sound E0 EOut cs0.2.1 hrem
  have he0 : ∀ e, dec.evalSet r0 e ↔ ∃ d ∈ E0, dec.evalLeafOf d = e := by
    simpa [h0] using com.evalSet_canonical hok0
      (by rw [aggrCheckCanonicalTree64_val_eq_leaves hok0]; exact hp0)
  have heO : ∀ e, optEvalSet64 dec.evalSet rOut e ↔ ∃ d ∈ EOut, dec.evalLeafOf d = e := by
    cases rOut with
    | none =>
      have hnil := csO.2.1 rfl
      subst hnil
      intro e; simp [optEvalSet64]
    | some ro =>
      dsimp only [aggrCheckOptionalTree64] at hO hokO
      simpa [optEvalSet64, hO] using com.evalSet_canonical hokO
        (by rw [aggrCheckCanonicalTree64_val_eq_leaves hokO]; exact hpO)
  set rem := (aggrExtractRemovedLeaf64 E0 EOut).removed
  refine ⟨(he0 _).mpr ⟨rem, hR.removed_mem, rfl⟩, ?_, fun e => ?_⟩
  · intro hmem
    obtain ⟨d, hd, hdeq⟩ := (heO _).mp hmem
    have hd0 : d ∈ E0 := (hR.before_iff d).mpr (.inr hd)
    have heq := com.evalLeafOf_inj (hEvalPre d hd0) (hEvalPre rem hR.removed_mem) hdeq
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

private theorem catalogPart64_decoded {preTbl : List ByteArray} {dec : AggrTreeDecoders64}
    (com : AggrTreeCommitments64 preTbl dec) (stmts : AggrTreeWireStmts64 preTbl dec)
    {l tb : List UInt8} {M : List Addr64}
    (hp : aggrCatalogPart64 (b2m16KeyDigest l) (ofBytes l) (ofBytes tb) = ⟨1, M, .nil⟩)
    (ml : baOf l ∈ preTbl)
    (mt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tb))) preTbl) :
    ∃ members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop,
      (∀ m, members m ↔ ∃ d ∈ M, dec.catalogMemberOf d = m) ∧
      ((∃ mode S Ax,
          dec.stmtOfDigest (b2m16KeyDigest l) =
            .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, members m ↔ m = (mode.bindingOf, S, Ax)) ∨
        dec.stmtOfDigest (b2m16KeyDigest l) = .catalogStmt members) := by
  unfold aggrCatalogPart64 at hp; dsimp only at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · split at hp
      · split at hp
        · cases hp
        · rename_i hce0
          have hce1 := (parseCheckEnv64_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hce0)
          split at hp
          · cases hp
          · rename_i hv35
            split at hp
            · cases hp
            · rename_i hasm0
              have hasm : (parseCheckEnv64 (ofBytes l)).assumptions = none := by
                cases ha : (parseCheckEnv64 (ofBytes l)).assumptions with
                | none => rfl
                | some _ => simp [ha, Refine.Aggregation.optAddr64Eq] at hasm0
              cases hp
              have hval := parseCheckEnv64_validator_mem hce1
              have hne4 : (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 4 := by
                intro h4; simp [h4] at hv35
              have hs := stmts.stmt_checkEnv hce1 ml
              dsimp only at hs
              rw [hasm] at hs
              have hcm := com.catalogMemberOf_checkEnv hce1 ml
              have hdis : (checkEnvModeOf (parseCheckEnv64 (ofBytes l)).ctx.validator
                  (addr64ToAddress (parseCheckEnv64 (ofBytes l)).ctx.binding)).isBindingDischarged = true ∧
                  (checkEnvModeOf (parseCheckEnv64 (ofBytes l)).ctx.validator
                  (addr64ToAddress (parseCheckEnv64 (ofBytes l)).ctx.binding)).bindingOf =
                  addr64ToAddress (parseCheckEnv64 (ofBytes l)).ctx.binding := by
                rcases hval with h | h | h
                · rw [h]; exact ⟨rfl, rfl⟩
                · exact (hne4 h).elim
                · rw [h]; exact ⟨rfl, rfl⟩
              refine ⟨fun m => m = dec.catalogMemberOf (b2m16Addr l),
                fun m => by simp [Refine.Aggr.B2M16.b2m16BytesToAddr_ofBytes, eq_comm],
                .inl ⟨_, _, _, hs, hdis.1, fun m => by rw [hcm, hdis.2]⟩⟩
      · split at hp
        · cases hp
        · rename_i hcat0
          have hcat1 := (parseCatalog64_ok_01 _).resolve_left (by simpa [beq_eq_false_iff_ne] using hcat0)
          have hok : (aggrCheckCanonicalTree64 (parseCatalog64 (ofBytes l)).members (ofBytes tb)).ok = 1 := by
            rw [hp]
          have hcan := com.catalogSet_canonical hok
            (by rw [aggrCheckCanonicalTree64_val_eq_leaves hok]; exact mt)
          rw [hp] at hcan
          have hs := stmts.stmt_catalog hcat1 ml
          exact ⟨dec.catalogSet (parseCatalog64 (ofBytes l)).members, hcan, .inr hs⟩

private theorem checkEnvModeOf_unlinked_of_345 {v : Nat} {b : _root_.Address}
    (hv : v = 3 ∨ v = 4 ∨ v = 5) : (checkEnvModeOf v b).isLinked = false := by
  rcases hv with rfl | rfl | rfl <;> rfl

/-- Construct `_root_.Aggr.AggrDerivation19` across all 19 aggregation shapes from a valid
`TreeRel` (given witness-local `AggrTreeCommitments64`, `AggrTreeWireStmts64`, leaf/external hooks
`FixedLeafProps`, leaf gates on `t.leaves`, and `t.EvalPreimagesIn preTbl`). -/
theorem TreeRel.toAggrDerivation19 {sem : AggrSem} {batchClaim : BatchClaimTy}
    {kb : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key} {idxV : Nat}
    {ap : AllowedParams64} {ad : Digest32Words} {preTbl : List ByteArray}
    (dec : AggrTreeDecoders64)
    (com : AggrTreeCommitments64 preTbl dec)
    (stmts : AggrTreeWireStmts64 preTbl dec)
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
    have hsL := stmts.stmt_checkEnv okL (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    obtain ⟨_, bLR, vLR⟩ := sameContextBase64_eq hw.sameBaseLR
    obtain ⟨_, bLO, vLO⟩ := sameContextBase64_eq hw.sameBaseLO
    obtain ⟨hJ, hAx⟩ := hw.addrJoinRel com.addrSet_canonical
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [hsL] at ihL
    rw [hsR, ← bLR, ← vLR] at ihR
    rw [hsO, ← bLO, ← vLO]
    exact .pairFlat
      (checkEnvModeOf_unlinked_of_345 (parseCheckEnv64_validator_mem okL))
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
    have hsL := stmts.stmt_checkEnv okL (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    obtain ⟨_, bLR, vLR⟩ := sameContextBase64_eq hw.sameBaseLR
    obtain ⟨_, bLO, vLO⟩ := sameContextBase64_eq hw.sameBaseLO
    obtain ⟨hJ, hAx⟩ := hw.addrStructuralJoinRel com.addrSet_canonical com.addrSet_nodeHash
      com.addrSet_merklePath (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [hsL] at ihL
    rw [hsR, ← bLR, ← vLR] at ihR
    rw [hsO, ← bLO, ← vLO]
    exact .pairStructural
      (checkEnvModeOf_unlinked_of_345 (parseCheckEnv64_validator_mem okL))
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
    have hsL := stmts.stmt_checkEnv okC (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_binding okB (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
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
    have hsL := stmts.stmt_checkEnv okL (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_checkEnv okR (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_checkEnv okO (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [hsL, aL] at ihL
    rw [hsR, aR] at ihR
    rw [hsO, aO, vO, bEq]
    have mkCls : ∀ (ctx : CheckEnvCtx64) (bb : List UInt8),
        (ctx.validator = 3 ∨ ctx.validator = 5) →
        (aggrContextClass64 ctx (ofBytes bb)).ok = 1 →
        (checkEnvModeOf ctx.validator (addr64ToAddress ctx.binding)).isBindingDischarged = true ∧
        (checkEnvModeOf ctx.validator (addr64ToAddress ctx.binding) =
            .literalClass (addr64ToAddress (aggrContextClass64 ctx (ofBytes bb)).cls) ∨
          sem.LiteralClassOf
            (checkEnvModeOf ctx.validator (addr64ToAddress ctx.binding)).bindingOf
            (addr64ToAddress (aggrContextClass64 ctx (ofBytes bb)).cls)) := by
      intro ctx bb hv35 hc
      rcases hv35 with h3 | h5
      · simp only [aggrContextClass64, h3, show (3 == 5) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true] at hc ⊢
        exact ⟨rfl, .inr (props.bindingClass_sound hc)⟩
      · simp only [aggrContextClass64, h5, beq_self_eq_true, ↓reduceIte]
        exact ⟨rfl, .inl rfl⟩
    obtain ⟨dL, kL⟩ := mkCls _ bL vL cL
    obtain ⟨dR, kR⟩ := mkCls _ bR vR cR
    rw [← cEq] at kR
    have mnd : aggrNodePreimage64 (parseCheckEnv64 (ofBytes l)).root
        (parseCheckEnv64 (ofBytes r)).root ∈ preTbl :=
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
    obtain ⟨mL, hmL, hstmtL⟩ := catalogPart64_decoded com stmts hpL
      (hsub _ (by simp [TreeRel.preimages]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    obtain ⟨mR, hmR, hstmtR⟩ := catalogPart64_decoded com stmts hpR
      (hsub _ (by simp [TreeRel.preimages]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    have hokO : (aggrCheckCanonicalTree64 (parseCatalog64 (ofBytes o)).members (ofBytes tbO)).ok = 1 := by
      rw [htO]
    have hcanO := com.catalogSet_canonical hokO
      (by rw [aggrCheckCanonicalTree64_val_eq_leaves hokO]
          exact fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
    rw [htO] at hcanO
    have hun := aggrAssertUnion64_sound hu
    have hsO := stmts.stmt_catalog okO (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsO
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
    have hs := stmts.stmt_dynamicLink hext.2.2.2.2.2.1 (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hs
    rw [hs]
    exact .dynamicLink (props.dynLink_valid hext (by simp [hbr]))
  | _, .dynamicLinkBridge o _ _ _ bBytes tB, hv, hlf, hsub, hevB => by
    obtain ⟨hext, _, ⟨spec, binding, tgt, codec, certConst, hbr, har, hbrel⟩, hvB⟩ := hv
    have ihB := tB.toAggrDerivation19 (batchClaim := batchClaim) dec com stmts props hvB hlf
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hevB
    have hHoldsB := _root_.Aggr.aggrDerivation19_invariant ihB
    have hs := stmts.stmt_dynamicLink hext.2.2.2.2.2.1 (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hs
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
    have hsL := stmts.stmt_evalAssumed ok0 (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_check okC1 (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_evalDischargeOut (parseEvalAssumed64_tag ok0) okO
      (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [hsL, hl0] at ihL
    rw [hsR, vC1, aC1] at ihR
    rw [hsO, hlO, ← eBn, ← eTgt, ← eAsm]
    have hChk := (_root_.Aggr.aggrDerivation19_invariant ihR).1 trivial _ rfl
    rw [← bC1] at hChk
    have hEvV := props.eqCheck_to_evalValid
      (hsub _ (by simp [TreeRel.preimages])) hpre okLeaf heqRec hChk
    have hRem := evalRemoveRel64_decoded com h0 hO hrem
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hEvPre
    have hAx := axiomsMerge_sound_of_preimages com.addrSet_canonical
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) haxOk
    have hiso := parseEvalDischargeOut64_isolation okO
    dsimp only at hiso
    cases hevo : (parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag
        (parseEvalAssumed64 (ofBytes l)).ctx.validator).evalOpt with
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
    have hsL := stmts.stmt_evalAssumed ok0 (hsub _ (by simp [TreeRel.preimages]))
    have hsR := stmts.stmt_dynamicLink okDL (hsub _ (by simp [TreeRel.preimages]))
    have hsO := stmts.stmt_evalDischargeOut (parseEvalAssumed64_tag ok0) okO
      (hsub _ (by simp [TreeRel.preimages]))
    dsimp only at hsL hsR hsO
    rw [hsL] at ihL
    rw [hsR] at ihR
    rw [hsO, ← eBn, ← eTgt, ← eAsm, ← haxEq]
    have hRem := evalRemoveRel64_decoded com h0 hO hrem
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hEvPre
    have mle : aggrLinkedEntryPreimage64 (parseDynamicLink64 (ofBytes r)).vkDigest
        (parseDynamicLink64 (ofBytes r)).entryIdx codec tgtConst certConst
        (parseEvalAssumption64 (ofBytes leafBytes)).typ dlSpec dlBind ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages, linkedEntryPreimagesFor, hbr])
    have mlf : aggrLeafPreimage64 (aggrLinkedEntryAddr64 (parseDynamicLink64 (ofBytes r)).vkDigest
        (parseDynamicLink64 (ofBytes r)).entryIdx codec tgtConst certConst
        (parseEvalAssumption64 (ofBytes leafBytes)).typ dlSpec dlBind) ∈ preTbl :=
      hsub _ (by simp [TreeRel.preimages, linkedEntryPreimagesFor, hbr])
    have hLR := props.linkedRecords_sound
      (hsub _ (by simp [TreeRel.preimages])) mle hpre rfl okLeaf
      hcirc hbr hvk hent hsp hbn hcod hin hout
    have hLM := linkedMerge64_some_sound com.linkedSet_leaf com.linkedSet_canonical mlf
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx]))
      (fun x hx => hsub x (by simp [TreeRel.preimages, hx])) hlm
    have hsome : ∃ x, (parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag
        (parseEvalAssumed64 (ofBytes l)).ctx.validator).linkedOpt = some x := by
      cases ho : (parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag
          (parseEvalAssumed64 (ofBytes l)).ctx.validator).linkedOpt with
      | none => rw [ho] at hlm; simp [aggrAssertLinkedMerge64] at hlm
      | some x => exact ⟨x, rfl⟩
    have hiso := parseEvalDischargeOut64_isolation okO
    dsimp only at hiso
    rcases hiso.2.2.2.1 hsome with ⟨h0v | h0v, hvO⟩ | ⟨h0v | h0v, hvO⟩ <;>
      · rw [hvO]; rw [h0v] at ihL
        exact .dischargeEvalViaDynamicLink rfl ihL ihR hRem hLR hLM

/-- Instantiate `TreeRel.toAggrDerivation19` with `canonicalAggrDecodersOn64 sum.preimages`
directly from `¬ Collision64 sum.hashed` and `NoZeroMerkleOn sum.preimages`. -/
theorem fixedTraversal_aggrDerivation19 {sem : AggrSem} {batchClaim : BatchClaimTy}
    {s : Source F} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables} {kA kV : Key}
    {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn64 sum.preimages)) :
    _root_.Aggr.AggrDerivation19 sem batchClaim
      ((canonicalAggrDecodersOn64 sum.preimages).stmtOfDigest od) :=
  let hB := hvSum.b2m16BindingOn nc hnoZero
  t.toAggrDerivation19 (canonicalAggrDecodersOn64 sum.preimages)
    (canonicalAggrDecodersOn64_commitments hB) (canonicalAggrDecodersOn64_wireStmts hB)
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn64 sum.preimages))
    {mode : _root_.Aggr.ValidatorMode _root_.Address}
    {S Ax : _root_.Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hRoot : (canonicalAggrDecodersOn64 sum.preimages).stmtOfDigest od =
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
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : PreimagesIn t.preimages sum.preimages)
    (hlfSub : t.leaves ⊆ sum.leaves)
    (hev : t.EvalPreimagesIn sum.preimages)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (props : FixedLeafProps sem kb kA kV idxV sum.preimages
      (canonicalAggrDecodersOn64 sum.preimages))
    {b : _root_.Address} {S Ax : _root_.Address → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (hRoot : (canonicalAggrDecodersOn64 sum.preimages).stmtOfDigest od =
      .checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) :
    ∀ x, S x → Valid b Ax Linked x := by
  have hd := fixedTraversal_aggrDerivation19 (batchClaim := batchClaim)
    hvSum t hvt hpre hlfSub hev nc hnoZero props
  rw [hRoot] at hd
  exact _root_.Aggr.aggrDerivation19_linked_checkEnv_sound_deterministic hLeafWf hBatchWf hStep hd

end Refine.Aggr.FixedTraversalRel

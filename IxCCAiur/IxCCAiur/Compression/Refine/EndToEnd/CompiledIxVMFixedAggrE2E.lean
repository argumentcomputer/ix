import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import CryptixProofs.CertiFRI.P3.ByteTranscript

/-! # End-to-end fixed 19-shape aggregation extraction and adaptive ROM risk bounds

Connects the deployed fixed-key verifier (`FixedVerifiedNode.extract`) and the
well-founded 19-shape traversal (`FixedTraversal.extract_tree`, including
Shapes `10–12` range trees and Shape `17` dynamic links) to compiled IxVM
`VSet.{u}` leaf conclusions (`compiled_ixvm_leaf_sound_withCap_fromExport_perChip`).

Every side condition is tracked explicitly rather than hidden or assumed:
* per-node `VerifiedNode`, `retainedOkB (frequent cs) link.cert`, and
  `SampleBound 64` (or `FixedSamples.Covered l cs`),
* per-child `< 2^40` proof serialization bounds and optional strong
  quotient-domain / `batchLogDegLeB 23` upgrades,
* cryptographic leaf knowledge (`VmChildStatementWithCap`) and recursive
  `TreeClosed` closure,
* explicit BLAKE3 `Collision` on the exact hashed byte strings of the tree.

For any `Q`-query adaptive adversary (without assuming independence across
selected nodes), the joint event of a covered sampling miss on any node or a
covered BLAKE3 collision among any tree's hashed bytes is bounded by
`Q^2 / 2^257 + Q * (Q - 1) / 2^257`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.EndToEnd.CompiledIxVMFixedAggrE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteTranscript
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor callableIndexFast)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.MultiStarkAggrPcd
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCCAiur.IxVM.CompiledChain (VerifiedIxVMProgramFields8BoundedWithCap rootChecksFields8B)
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure WireBridge Refine.Lenient
open Refine.Range (Collision Collision64)
open Refine.Aggr.B2M16 (b2m16Prefix32Bytes)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

universe u

/-! ## Covered BLAKE3 collision and adaptive sampling bounds in the byte-ROM -/

/-- Exact word-for-word embedding of `StarkWire.Digest32` into `Cryptix.CertiFRI.P3.Digest`. -/
def digestOfDigest32 (d : Digest32) : Digest :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Explicit log coverage for hashed byte strings: each `x ∈ xs` is a valid
byte list whose concrete 32-byte `B2M16` prefix digest is recorded in `l` at `tInput .v6Batch`. -/
def HashCovered (l : Log ByteAns) (xs : List ByteList) : Prop :=
  ∀ x ∈ xs, CompressWrapSpec.ValidBytes x ∧
    l.dlookup (tInput .v6Batch (byteListToByteArray x)) =
      some (digestOfDigest32 (b2m16Prefix32Bytes x))

private theorem byteList_eq_of_byteArray_eq {a b : ByteList}
    (ha : CompressWrapSpec.ValidBytes a) (hb : CompressWrapSpec.ValidBytes b)
    (heq : byteListToByteArray a = byteListToByteArray b) : a = b := by
  have h := congrArg (fun x => ofUInt8List x.data.toList) heq
  simpa only [byteListToByteArray, List.toList_toArray,
    CompressWrapSpec.ofUInt8List_byteListToUInt8List ha,
    CompressWrapSpec.ofUInt8List_byteListToUInt8List hb] using h

/-- A concrete `B2M16` 32-byte prefix collision among covered byte strings implies a
`DigestCollision` in the byte-oracle log `l`. -/
theorem digestCollision_of_hashCovered_collision {l : Log ByteAns} {xs : List ByteList}
    (hcov : HashCovered l xs) (hcol : Collision64 xs) : DigestCollision l := by
  obtain ⟨a, ha, b, hb, hne, hhash⟩ := hcol
  obtain ⟨va, hla⟩ := hcov a ha
  obtain ⟨vb, hlb⟩ := hcov b hb
  by_contra hnc
  have hmemA := List.of_mem_dlookup hla
  have hmemB := List.of_mem_dlookup hlb
  have hq := Cryptix.CertiFRI.Oracle.eq_of_not_logCollision hnc hmemA hmemB
    (z := digestOfDigest32 (b2m16Prefix32Bytes a)) rfl (by rw [hhash])
  exact hne (byteList_eq_of_byteArray_eq va vb (tInput_inj hq))

/-- **Adaptive covered collision bound.** For any `Q`-query computation, the
probability that there exists *any* covered list of hashed byte strings (such as
an adaptively selected fixed aggregation tree's `sum.hashed`) containing a
`B2M16` 32-byte prefix collision is at most `1 / 2^256 * Q * (Q - 1) / 2`. No independence
assumption is made. -/
theorem adaptive_tree_collision_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ xs : List ByteList, HashCovered l xs ∧ Collision64 xs) c [] ≤
      1 / 2 ^ 256 * (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
  refine le_trans (prob_mono_of_outcome ?_) (prob_digestCollision_le hc)
  rintro _ _ _ ⟨xs, hcov, hcol⟩
  exact digestCollision_of_hashCovered_collision hcov hcol

/-- **Adaptive multi-node sampling miss bound.** Even when an adversary
adaptively selects an arbitrary tree of traces `traces`, if every trace in
`traces` is covered by `l`, the probability that *any* trace in `traces` fails
`SampleBound 64` is bounded by a single `Q^2 / 2^257`, with no union bound over
the tree size and no independence assumption. -/
theorem adaptive_tree_sampling_miss_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ traces : List (List (Call F)),
      (∀ cs ∈ traces, Refine.Aggr.FixedSamples.Covered l cs) ∧
      (∃ cs ∈ traces, ¬ SampleBound 64 cs)) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine le_trans (prob_mono_of_outcome ?_) (Refine.Aggr.FixedSamples.covered_failure_le hc)
  rintro _ _ _ ⟨traces, hcov, cs, hmem, hfail⟩
  exact ⟨cs, hcov cs hmem, hfail⟩

/-- **Combined adaptive fixed-extraction failure bound.** Bounds the joint
probability that a `Q`-query adaptive adversary triggers *either* a covered
sampling failure on any selected node *or* a covered `B2M16` prefix collision on any
list of hashed byte strings. -/
theorem adaptive_fixed_extraction_risk_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l =>
      (∃ cs : List (Call F), Refine.Aggr.FixedSamples.Covered l cs ∧ ¬ SampleBound 64 cs) ∨
      (∃ xs : List ByteList, HashCovered l xs ∧ Collision64 xs)) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 + 1 / 2 ^ 256 * (Q : ℝ) * ((Q : ℝ) - 1) / 2 :=
  (prob_le_add_of_outcome fun _ _ _ h => h).trans
    (add_le_add (Refine.Aggr.FixedSamples.covered_failure_le hc) (adaptive_tree_collision_le hc))

/-- Specialize the adaptive sampling and collision bound to a setup + adversary
+ ROM verifier experiment (`experiment V (afterSetup setup adv) root`). -/
theorem adaptive_experiment_fixed_risk_le
    {K A Node : Type} {setup : OracleComp ByteAns K} {NS : Nat} (hS : setup.QueryBound NS)
    (V : RomVerifier ByteAns Node)
    (adv : K → OracleComp ByteAns A) {Q : Nat} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) :
    prob (fun _ l =>
      (∃ cs : List (Call F), Refine.Aggr.FixedSamples.Covered l cs ∧ ¬ SampleBound 64 cs) ∨
      (∃ xs : List ByteList, HashCovered l xs ∧ Collision64 xs))
      (Ix.Cert.Aggr.Recursion.experiment V
        (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
      ((NS + Q + V.queries : Nat) : ℝ) ^ 2 / 2 ^ 257 +
      1 / 2 ^ 256 * ((NS + Q + V.queries : Nat) : ℝ) * (((NS + Q + V.queries : Nat) : ℝ) - 1) / 2 := by
  have hA : (Ix.Cert.Aggr.Recursion.afterSetup setup adv).QueryBound (NS + Q) :=
    hS.bind fun k => by
      simpa using (hQ k).bind (m := 0) fun a => queryBound_pure (k, a) 0
  exact adaptive_fixed_extraction_risk_le (queryBound_experiment V hA root)

/-! ## Deployed fixed observations from `VerifiedNode` -/

section Deployed

variable {s : Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
  {kA kV : Key} {sysA sysV : System Goldilocks Digest}
  {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
  {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
  {hvA : ComputesByteVerifier
    (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
  {hvV : ComputesByteVerifier
    (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
  {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}

/-- **Deployed fixed observations selector (fixed-key analogue of
`CompiledIxVMAggrExecution.observations_of_deployed`).**
For each `VerifiedNode`, extracts its source call trace via
`FixedVerifiedNode.extract`. Whenever the compiler retention check and
`SampleBound 64` hold on that trace, `read m` holds the resulting `NodeStep`.
Whenever `read m = none` on a `VerifiedNode`, the theorem exposes the exact
trace `cs` that failed either `retainedOkB` or `SampleBound 64` (the latter
bounded by `Q^2 / 2^257` under `FixedSamples.Covered l cs`). -/
theorem observations_of_deployed_fixed
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) :
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call F))),
      (∀ m, (read m).isSome = true → VerifiedNode idxA l m hvA hvV) ∧
      (∀ m, VerifiedNode idxA l m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)) := by
  classical
  have pick (m : ByteNode) :
      ∃ p : Option (NodeStep s kb tbl idxA m) × Option (List (Call F)),
        (p.1.isSome = true → VerifiedNode idxA l m hvA hvV) ∧
        (VerifiedNode idxA l m hvA hvV →
          ∃ cs, p.2 = some cs ∧
            ((∃ step, p.1 = some step ∧ step.cs = cs) ∨
              retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
              ¬ SampleBound 64 cs)) := by
    by_cases hver : VerifiedNode idxA l m hvA hvV
    · obtain ⟨ad, od, r, t, cs, hclaim, -, -, hcont⟩ :=
        Refine.Aggr.FixedVerifiedNode.extract P.decA hchkA hsA linkA P.code P.checks P.valid
          P.table P.kbSize hver
      by_cases hret : retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = true
      · by_cases hsamp : SampleBound 64 cs
        · have hexec := (hcont hret).1
          let step : NodeStep s kb tbl idxA m :=
            ⟨ad, od, r, t, cs, hclaim, Refine.Aggr.FixedRangeExecution.extract P.code hexec hsamp⟩
          exact ⟨(some step, some cs), fun _ => hver,
            fun _ => ⟨cs, rfl, .inl ⟨step, rfl, rfl⟩⟩⟩
        · exact ⟨(none, some cs), (fun h => by cases h),
            fun _ => ⟨cs, rfl, .inr (.inr hsamp)⟩⟩
      · exact ⟨(none, some cs), (fun h => by cases h),
          fun _ => ⟨cs, rfl, .inr (.inl (Bool.eq_false_iff.mpr hret))⟩⟩
    · exact ⟨(none, none), (fun h => by cases h), fun h => (hver h).elim⟩
  choose picked hspec using pick
  refine ⟨fun m => (picked m).1, fun m => (picked m).2,
    fun m => (hspec m).1, fun m => (hspec m).2, fun hcl => extract_tree P hcl⟩

/-- **Construct the `aggregation-c` `DigestLink` from runnable checks (`buildExportedOf`)** via
`Ix.Cert.ProgramBridge.programLink_unit_exact_of_checks`: builds `linkA : DigestLink s
"MultiStark::ix_aggr" kA sysA TA idxA` with `linkA.result = .tuple []` and exact certificate
equality `(⟨linkA.id, linkA.cert⟩ = ⟨idA, certA⟩)`. -/
theorem aggregationC_digestLink_of_checks
    {groupsA : List (String × List String)} {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    {exA : Aiur.Execution.Export Fp}
    (hbA : buildExportedOf s "MultiStark::ix_aggr" groupsA = .ok ⟨idA, certA⟩)
    (hexA : s.exportExecution ["MultiStark::ix_aggr"] = .ok exA)
    (hkA : formalKeyOfCertOf certA exA idxA = .ok kA)
    (hsA : kA.toPinnedSystem = some sysA)
    (hrootA : rootChecksOfB certA [8, 8]
      (callableIndexFast (certBytecodeOf certA exA)) idxA = true) :
    let TA := Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
      (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables
    kA.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysA TA] ∧
      ∃ linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA,
        linkA.result = .tuple [] ∧
        (⟨linkA.id, linkA.cert⟩ : Σ i, CompiledCertOf s "MultiStark::ix_aggr" i) = ⟨idA, certA⟩ :=
  programLink_unit_exact_of_checks hbA hexA hkA hsA hrootA

/-- **Construct the `aggregation-c` `DigestLink` from runnable checks (`buildFromExport`,
covering `Modules.Prepared.exportExecutionFromInlined`)** via
`Ix.Cert.ProgramBridge.programLink_unit_exact_fromExport_of_checks`. -/
theorem aggregationC_digestLink_fromExport_of_checks
    {groupsA : List (String × List String)} {exA : Aiur.Execution.Export Fp}
    {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    (hbA : buildFromExport s "MultiStark::ix_aggr" groupsA exA = .ok ⟨idA, certA⟩)
    (hkA : formalKeyOfCertOf certA exA idxA = .ok kA)
    (hsA : kA.toPinnedSystem = some sysA)
    (hrootA : rootChecksOfB certA [8, 8]
      (callableIndexFast (certBytecodeOf certA exA)) idxA = true) :
    let TA := Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
      (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables
    kA.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysA TA] ∧
      ∃ linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA,
        linkA.result = .tuple [] ∧
        (⟨linkA.id, linkA.cert⟩ : Σ i, CompiledCertOf s "MultiStark::ix_aggr" i) = ⟨idA, certA⟩ :=
  programLink_unit_exact_fromExport_of_checks hbA hkA hsA hrootA

/-- **Deployed fixed observations selector with constructed `aggregation-c` `DigestLink`
(`buildExportedOf`)**: discharges the `linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA`
premise of `observations_of_deployed_fixed` directly from the runnable `aggregation-c` build,
key-generation, and root checks via `programLink_unit_exact_of_checks`, exposing `certA` directly
in the `retainedOkB` branch. -/
theorem observations_of_deployed_fixed_of_checks
    {groupsA : List (String × List String)} {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    {exA : Aiur.Execution.Export Fp}
    (hbA : buildExportedOf s "MultiStark::ix_aggr" groupsA = .ok ⟨idA, certA⟩)
    (hexA : s.exportExecution ["MultiStark::ix_aggr"] = .ok exA)
    (hkA : formalKeyOfCertOf certA exA idxA = .ok kA)
    (hsA : kA.toPinnedSystem = some sysA)
    (hrootA : rootChecksOfB certA [8, 8]
      (callableIndexFast (certBytecodeOf certA exA)) idxA = true)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default)
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
          (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables)) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
        (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables) false true = true)
    (l : Log ByteAns) :
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call F))),
      (∀ m, (read m).isSome = true → VerifiedNode idxA l m hvA hvV) ∧
      (∀ m, VerifiedNode idxA l m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)) := by
  obtain ⟨_, linkA, _, hcertEq⟩ :=
    aggregationC_digestLink_of_checks hbA hexA hkA hsA hrootA
  have hobs := observations_of_deployed_fixed hvA hvV P hchkA hsA linkA l
  have hretEq : ∀ cs,
      retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert =
        retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA := by
    intro cs
    have hc : (⟨linkA.id, linkA.cert⟩ : Σ i, CompiledCertOf s "MultiStark::ix_aggr" i) =
        ⟨idA, certA⟩ := hcertEq
    cases linkA with
    | mk idL certL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      dsimp only at hc ⊢
      cases hc
      rfl
  obtain ⟨read, traceOf, h1, h2, h3⟩ := hobs
  refine ⟨read, traceOf, h1, fun m hm => ?_, h3⟩
  obtain ⟨cs, htr, hcase⟩ := h2 m hm
  refine ⟨cs, htr, ?_⟩
  rcases hcase with hstep | hret | hsamp
  · exact .inl hstep
  · exact .inr (.inl (by rwa [← hretEq cs]))
  · exact .inr (.inr hsamp)

/-- **Deployed fixed observations selector with constructed `aggregation-c` `DigestLink`
(`buildFromExport`, matching `Modules.Prepared.exportExecutionFromInlined`)**. -/
theorem observations_of_deployed_fixed_fromExport_of_checks
    {groupsA : List (String × List String)} {exA : Aiur.Execution.Export Fp}
    {idA : String → Except String Nat}
    {certA : CompiledCertOf s "MultiStark::ix_aggr" idA}
    (hbA : buildFromExport s "MultiStark::ix_aggr" groupsA exA = .ok ⟨idA, certA⟩)
    (hkA : formalKeyOfCertOf certA exA idxA = .ok kA)
    (hsA : kA.toPinnedSystem = some sysA)
    (hrootA : rootChecksOfB certA [8, 8]
      (callableIndexFast (certBytecodeOf certA exA)) idxA = true)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default)
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
          (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables)) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
        (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables) false true = true)
    (l : Log ByteAns) :
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call F))),
      (∀ m, (read m).isSome = true → VerifiedNode idxA l m hvA hvV) ∧
      (∀ m, VerifiedNode idxA l m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)) := by
  obtain ⟨_, linkA, _, hcertEq⟩ :=
    aggregationC_digestLink_fromExport_of_checks hbA hkA hsA hrootA
  have hobs := observations_of_deployed_fixed hvA hvV P hchkA hsA linkA l
  have hretEq : ∀ cs,
      retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert =
        retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) certA := by
    intro cs
    have hc : (⟨linkA.id, linkA.cert⟩ : Σ i, CompiledCertOf s "MultiStark::ix_aggr" i) =
        ⟨idA, certA⟩ := hcertEq
    cases linkA with
    | mk idL certL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      dsimp only at hc ⊢
      cases hc
      rfl
  obtain ⟨read, traceOf, h1, h2, h3⟩ := hobs
  refine ⟨read, traceOf, h1, fun m hm => ?_, h3⟩
  obtain ⟨cs, htr, hcase⟩ := h2 m hm
  refine ⟨cs, htr, ?_⟩
  rcases hcase with hstep | hret | hsamp
  · exact .inl hstep
  · exact .inr (.inl (by rwa [← hretEq cs]))
  · exact .inr (.inr hsamp)

/-! ## Connecting reached IxVM leaves to compiled `VSet.{u}` conclusions -/

/-- Upgrade any reached IxVM leaf `(leafOd, leafNode)` from `TreeSummary.leaves`
(including Shape-12 assembled range roots) to `IxVMVSetFullLeafConclusion hΩ d`,
given its `< 2^40` proof-size bound, the cryptographic leaf knowledge premise
`VmChildStatementWithCap`, and the pinned per-chip compiled IxVM build. -/
theorem leaf_vset_of_fixed_leaf
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey kb = some kV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    {leafOd : Digest32Words} {leafNode : ByteNode}
    (hgates : LeafChildGates kA kV idxV kb leafOd leafNode)
    (hfit : leafNode.2.2.size < 2 ^ 40)
    (hknow : CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
      idxV leafNode) :
    ∃ d : Digest8, leafOd = digest32OfDigest8 d ∧ IxVMVSetFullLeafConclusion hΩ d := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨-, hvm, B, -, -, hsize, hsmall⟩ := hgates
  rw [hsize] at hfit
  obtain ⟨-, -, -, ⟨d, hcl, hod, -⟩, -⟩ := hsmall hfit
  exact ⟨d, hod, ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hsound (hknow hvm d hcl))⟩

/-- **Full 19-shape fixed aggregation E2E capstone.**
From `StaticPolicy`, deployed fixed observations `read` (`observations_of_deployed_fixed`),
a well-founded `TreeClosed` witness on `read`, and the per-chip compiled IxVM
build checks, recover `sum : TreeSummary s` such that either there is an explicit
BLAKE3 `Collision` on `sum.hashed`, or:
1. every reached IxVM leaf (including Shape-12 assembled range roots) satisfies
   `LeafChildGates`, and under its `< 2^40` size bound and `VmChildStatementWithCap`
   yields `IxVMVSetFullLeafConclusion hΩ d`,
2. every visited recursive child node satisfies `RecursiveChildGates`, and
3. every Shape-17 dynamic link exposes its `ExternalCall` witness. -/
theorem fixed_aggr_vset_of_treeClosed
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
             (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨sum, htr, hres⟩ := extract_tree P hclosed
  refine ⟨sum, htr, ?_⟩
  rcases hres with hcol | hval
  · exact .inl hcol
  · refine .inr ⟨hval, fun lf hlf hfit hknow => ?_⟩
    exact leaf_vset_of_fixed_leaf hΩ hProg hbV hkV hsV P.decV hfixedV hrootV hpinV
      (hval.1 lf hlf) hfit hknow

/-- **Outer compact proof to fixed 19-shape aggregation tree.**
Connects an outer compact step (`OuterCompactStepWitnessed`) targeting the
pinned aggregation key `vkA` and claim bytes `cb` directly to the fixed
19-shape traversal (`FixedTraversal.extract_tree`, including Shapes `10–12`
range trees and Shape `17` dynamic links) and compiled IxVM `VSet.{u}` leaves,
without going through the generic mirror that fails on IxVM-C circuit 134. -/
theorem fixed_outer_aggr_of_known_target
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {cp : ByteArray × ByteArray} {m : ByteNode} {cb : ByteArray}
    (hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m)
    (hlen : cb.size < 2 ^ 35)
    (hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure cb)))])
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d m od) :
    (m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
               (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
    (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
    (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb) := by
  rcases Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompactStepWitnessed_knownTarget
      hstep hlen hcl with ⟨hk, hc, _⟩ | hcol
  · exact .inl ⟨hk, hc, fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV
      hpinV hclosed⟩
  · exact .inr hcol

end Deployed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestCollision_of_hashCovered_collision

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_tree_collision_le

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_tree_sampling_miss_le

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_fixed_extraction_risk_le

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_experiment_fixed_risk_le

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.aggregationC_digestLink_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregationC_digestLink_of_checks

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.aggregationC_digestLink_fromExport_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregationC_digestLink_fromExport_of_checks

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixed_of_checks

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed_fromExport_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixed_fromExport_of_checks

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_vset_of_fixed_leaf

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target

/-! ## Plain-input (`DomainSep.plainInput`) covered BLAKE3 collision bounds

Preserves `HashCovered` above intact (for pinned closure manifests) while adding the
domain-separated `DomainSep.plainInput` (`⟨Blake3.iv, 0, payload⟩`) coverage predicate
matching `blake3HashBytes` under `Cryptix.CertiFRI.P3.Encoding.keyedDigest` and disjoint from
all `v6` `derive_key` transcript and Merkle domains. -/

/-- Explicit log coverage for hashed byte strings at `DomainSep.plainInput`
(`⟨Blake3.iv, 0, payload⟩`), matching `blake3HashBytes` under `Cryptix.CertiFRI.P3.Encoding.keyedDigest`. -/
def HashCoveredPlain (l : Log ByteAns) (xs : List ByteList) : Prop :=
  ∀ x ∈ xs, CompressWrapSpec.ValidBytes x ∧
    l.dlookup (DomainSep.plainInput (byteListToByteArray x)) =
      some (digestOfDigest32 (blake3HashBytes x))

/-- `DomainSep.plainInput` is injective in its byte payload. -/
theorem plainInput_inj {a b : ByteArray}
    (h : DomainSep.plainInput a = DomainSep.plainInput b) : a = b :=
  congrArg DomainSep.KeyedInput.payload h

private theorem digest_eq_of_digestToCV_eq {a b : Digest}
    (h : Ix.Cert.MultiStark.digestToCV a = Ix.Cert.MultiStark.digestToCV b) : a = b := by
  cases a; cases b
  simp only [Ix.Cert.MultiStark.digestToCV, Vector.mk.injEq, Array.mk.injEq,
    List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- At `Cryptix.CertiFRI.P3.Encoding.keyedDigest`, querying `DomainSep.plainInput` on a
valid byte list of length `≤ 1024 * 2^64` matches plain `blake3HashBytes`. -/
theorem keyedDigest_plainInput_eq_blake3 {x : ByteList}
    (hv : CompressWrapSpec.ValidBytes x) (hlen : byteListLen x ≤ 1024 * 2 ^ 64) :
    Cryptix.CertiFRI.P3.Encoding.keyedDigest (DomainSep.plainInput (byteListToByteArray x)) =
      digestOfDigest32 (blake3HashBytes x) := by
  apply digest_eq_of_digestToCV_eq
  have h1 := Ix.Cert.MultiStark.hashBlocksWith_bytesBlock_eq_digestCVWith
    Cryptix.CertiFRI.P3.Blake3.iv 0 (byteListToByteArray x)
  have h2 := CompressWrapSpec.blake3HashBytesWithCv_eq_multiStarkDigestCVWith
    blake3IV 0 ⟨by decide, by decide⟩ hv hlen
  have hiv : Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3.iv =
      CompressWrapSpec.digest32ToCV blake3IV := rfl
  have hto : ∀ d : Digest32,
      Ix.Cert.MultiStark.digestToCV (digestOfDigest32 d) = CompressWrapSpec.digest32ToCV d :=
    fun _ => rfl
  change Ix.Cert.MultiStark.digestToCV
      (Cryptix.CertiFRI.P3.Blake3.hashBlocksWith Cryptix.CertiFRI.P3.Blake3.iv 0 (byteListToByteArray x).size
        (Cryptix.CertiFRI.P3.Blake3.bytesBlock (byteListToByteArray x))) = _
  have hlit0 : ∀ h, u32Lit 0 h = (0 : UInt32) := fun _ => rfl
  rw [h1, hto, blake3HashBytes, hiv]
  simpa only [hlit0, byteListToByteArray, List.toList_toArray] using h2.symm

/-- Any valid byte-list collection (`≤ 1024 * 2^64` bytes each) whose
`DomainSep.plainInput` queries are logged with `Cryptix.CertiFRI.P3.Encoding.keyedDigest`
satisfies `HashCoveredPlain`. -/
theorem hashCoveredPlain_of_keyedDigest {l : Log ByteAns} {xs : List ByteList}
    (hvalid : ∀ x ∈ xs, CompressWrapSpec.ValidBytes x ∧ byteListLen x ≤ 1024 * 2 ^ 64)
    (hlogged : ∀ x ∈ xs, l.dlookup (DomainSep.plainInput (byteListToByteArray x)) =
      some (Cryptix.CertiFRI.P3.Encoding.keyedDigest (DomainSep.plainInput (byteListToByteArray x)))) :
    HashCoveredPlain l xs := by
  intro x hx
  obtain ⟨hv, hlen⟩ := hvalid x hx
  exact ⟨hv, (hlogged x hx).trans (congrArg some (keyedDigest_plainInput_eq_blake3 hv hlen))⟩

/-- `DomainSep.plainInput` queries are disjoint from `tInput .v6Batch` queries. -/
theorem plainInput_ne_tInput_v6Batch (a b : ByteArray) :
    DomainSep.plainInput a ≠ tInput .v6Batch b :=
  (DomainSep.transcriptInput_ne_plainInput .v6Batch b a).symm

/-- Non-vacuity check: `HashCoveredPlain` is satisfied by a concrete `keyedDigest` log entry
for the empty byte list. -/
theorem hashCoveredPlain_nonvacuous_nil :
    HashCoveredPlain
      [⟨DomainSep.plainInput ByteArray.empty,
        Cryptix.CertiFRI.P3.Encoding.keyedDigest (DomainSep.plainInput ByteArray.empty)⟩]
      [.nil] := by
  apply hashCoveredPlain_of_keyedDigest
  · intro x hx
    cases List.mem_singleton.mp hx
    exact ⟨trivial, by decide⟩
  · intro x hx
    cases List.mem_singleton.mp hx
    have he : byteListToByteArray .nil = ByteArray.empty := rfl
    rw [he]
    simp

/-- A concrete BLAKE3 collision among plain-covered byte strings implies a
`DigestCollision` in the byte-oracle log `l`. -/
theorem digestCollision_of_hashCoveredPlain_collision {l : Log ByteAns} {xs : List ByteList}
    (hcov : HashCoveredPlain l xs) (hcol : Collision xs) : DigestCollision l := by
  obtain ⟨a, ha, b, hb, hne, hhash⟩ := hcol
  obtain ⟨va, hla⟩ := hcov a ha
  obtain ⟨vb, hlb⟩ := hcov b hb
  by_contra hnc
  have hmemA := List.of_mem_dlookup hla
  have hmemB := List.of_mem_dlookup hlb
  have hq := Cryptix.CertiFRI.Oracle.eq_of_not_logCollision hnc hmemA hmemB
    (z := digestOfDigest32 (blake3HashBytes a)) rfl (by rw [hhash])
  exact hne (byteList_eq_of_byteArray_eq va vb (plainInput_inj hq))

/-- Adaptive plain-input covered collision bound. -/
theorem adaptive_tree_collision_plain_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ xs : List ByteList, HashCoveredPlain l xs ∧ Collision xs) c [] ≤
      1 / 2 ^ 256 * (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
  refine le_trans (prob_mono_of_outcome ?_) (prob_digestCollision_le hc)
  rintro _ _ _ ⟨xs, hcov, hcol⟩
  exact digestCollision_of_hashCoveredPlain_collision hcov hcol

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.keyedDigest_plainInput_eq_blake3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyedDigest_plainInput_eq_blake3

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_plain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_tree_collision_plain_le

end Refine.EndToEnd.CompiledIxVMFixedAggrE2E

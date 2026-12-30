import IxCCAiur.Compression.Refine.Aggr.FixedTraversalRooted
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E

/-! # Rooted twins of the fixed 19-shape aggregation end-to-end theorems

`CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed`, `fixed_aggr_vset_of_treeClosed` and
`fixed_outer_aggr_of_known_target` conclude `∃ sum : TreeSummary s, …` in the shape of
`FixedTraversal.extract_tree`, which the empty summary satisfies with no hypothesis.

The three theorems here have the same hypotheses and conclude in addition, through
`FixedTraversalRooted.extract_tree_rooted`, that the root's trace is recorded in `sum.traces` and
that, short of a BLAKE3 collision among `sum.hashed`, the summary covers the tree under the root
(`FixedTraversalRooted.TreeCovered`). Each implies its original. No existing declaration is changed.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E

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
open Refine.Range (Collision64)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal
open Refine.Aggr.FixedTraversalRooted
open Refine.EndToEnd.CompiledIxVMFixedAggrE2E

universe u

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

/-- **Rooted deployed fixed observations selector.** `observations_of_deployed_fixed` with the
rooted extraction in its third conjunct: for every `TreeClosed` witness on the selected `read`, the
recovered summary contains the root's trace and, short of a collision, covers the tree under the
root. -/
theorem observations_of_deployed_fixed_rooted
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
          (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
          (Collision64 sum.hashed ∨
            (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             TreeCovered (kb := kb) read vkA blob sum d n od))) := by
  obtain ⟨read, traceOf, h1, h2, -⟩ := observations_of_deployed_fixed hvA hvV P hchkA hsA linkA l
  exact ⟨read, traceOf, h1, h2, fun hcl => extract_tree_rooted P hcl⟩

/-- **Rooted full 19-shape fixed aggregation E2E capstone.** `fixed_aggr_vset_of_treeClosed` with
the summary tied to the root: the root's trace is in `sum.traces`, and either there is an explicit
BLAKE3 `Collision` on `sum.hashed`, or the summary is valid, covers the tree under the root
(`TreeCovered`), and every recorded IxVM leaf yields `IxVMVSetFullLeafConclusion` under its
`< 2^40` size bound and `VmChildStatementWithCap`. -/
theorem fixed_aggr_vset_of_treeClosed_rooted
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
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
             (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨sum, htr, hroot, hres⟩ := extract_tree_rooted P hclosed
  refine ⟨sum, htr, hroot, ?_⟩
  rcases hres with hcol | ⟨hval, hcov⟩
  · exact .inl hcol
  · refine .inr ⟨hval, hcov, fun lf hlf hfit hknow => ?_⟩
    exact leaf_vset_of_fixed_leaf hΩ hProg hbV hkV hsV P.decV hfixedV hrootV hpinV
      (hval.1 lf hlf) hfit hknow

/-- **Rooted outer compact proof to fixed 19-shape aggregation tree.**
`fixed_outer_aggr_of_known_target` with the summary tied to the root `m` of the outer step. -/
theorem fixed_outer_aggr_of_known_target_rooted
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
        (∃ step, read m = some step ∧ step.cs ∈ sum.traces) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           TreeCovered (kb := kb) read vkA blob sum d m od ∧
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
  · exact .inl ⟨hk, hc, fixed_aggr_vset_of_treeClosed_rooted hΩ P hProg hbV hkV hsV hfixedV hrootV
      hpinV hclosed⟩
  · exact .inr hcol

/-- The rooted capstone implies the original conclusion of `fixed_aggr_vset_of_treeClosed`. -/
theorem fixed_aggr_vset_conclusion_of_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {exV : Aiur.Execution.Export Fp} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (h : ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
             (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) :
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
  obtain ⟨sum, htr, -, hres⟩ := h
  exact ⟨sum, htr, hres.imp id (fun hv => ⟨hv.1, hv.2.2⟩)⟩

end Deployed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.observations_of_deployed_fixed_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixed_rooted

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_rooted

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_rooted

end Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E

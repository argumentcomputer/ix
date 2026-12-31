import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E

/-!
# Fixed-tree consumers that require a compatible leaf wire

The fixed traversal records the original 10-field child claims. The VM theorem
accepts 18 fields. These applications remain separate from the checked observation
and coverage results, and the closure manifest continues to include them.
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
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor callableIndexFast)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.MultiStarkAggrPcd
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCCAiur.IxVM.CompiledChain (VerifiedIxVMProgramFields16BoundedWithCap rootChecksFields16B)
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure WireBridge Refine.Lenient
open Refine.Range (Collision Collision64)
open Refine.Aggr.B2M16 (b2m16Prefix32Bytes)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode)
open Refine.Aggr.FixedChildBridge
open Refine.Aggr.FixedTraversal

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
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey kb = some kV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    {leafOd : Digest32Words} {leafNode : ByteNode}
    (hgates : LeafChildGates kA kV idxV kb leafOd leafNode)
    (hfit : leafNode.2.2.size < 2 ^ 40)
    (hknow : CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
      idxV leafNode) :
    ∃ d : Digest16, leafOd = digest32OfDigest8 d ∧ IxVMVSetFullLeafConclusion hΩ d := by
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
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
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
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
    (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
    (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb) := by
  rcases Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompactStepWitnessed_knownTarget
      hstep hlen hcl with ⟨hk, hc, _⟩ | hcol
  · exact .inl ⟨hk, hc, fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV
      hpinV hclosed⟩
  · exact .inr hcol

end Deployed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_vset_of_fixed_leaf

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target

end Refine.EndToEnd.CompiledIxVMFixedAggrE2E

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
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor callableIndexFast)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.MultiStarkAggrPcd
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCCAiur.IxVM.CompiledChain (VerifiedIxVMProgramFields16BoundedWithCap rootChecksFields16B)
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

/-- **Rooted full 19-shape fixed aggregation E2E capstone.** `fixed_aggr_vset_of_treeClosed` with
the summary tied to the root: the root's trace is in `sum.traces`, and either there is an explicit
B2M16 prefix `Collision64` on `sum.hashed`, or the summary is valid, covers the tree under the root
(`TreeCovered`), and every recorded IxVM leaf yields `IxVMVSetFullLeafConclusion` under its
`< 2^40` size bound and `VmChildStatementWithCap`. -/
theorem fixed_aggr_vset_of_treeClosed_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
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
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {cp : ByteArray × ByteArray} {m : ByteNode} {cb : ByteArray}
    (hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m)
    (hlen : cb.size < 2 ^ 35)
    (hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure cb)))])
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
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
    (∃ x, x ≠ vkA ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure vkA) ∨
    (∃ x, x ≠ cb ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure cb) := by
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
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) :
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV
             (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨sum, htr, -, hres⟩ := h
  exact ⟨sum, htr, hres.imp id (fun hv => ⟨hv.1, hv.2.2⟩)⟩

end Deployed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_rooted

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_rooted

end Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.StreamDriverFixedE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.StreamBindings (checkLinked)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire
open Refine.Lenient
open Refine.Range (Collision64)
open Refine.Aggr.FixedChildBridge Refine.Aggr.FixedTraversal
open Refine.EndToEnd.CompiledIxVM128
  (verifiedFields16_of_checkLinked
   verifiedFields16_of_checkLinked_runFir
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip_runFir
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip_runFir)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion
   ixvmVSetFullLeafConclusion_of_compiledConclusion
   ixvmVSetFullTwoRunConclusion_of_conclusions
   CompiledIxVMVSetFullConsumerFails VmChildStatementWithCap
   compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode)
open Refine.EndToEnd.CompiledIxVMFixedAggrE2E
  (observations_of_deployed_fixed leaf_vset_of_fixed_leaf
   fixed_aggr_vset_of_treeClosed fixed_outer_aggr_of_known_target)
open Refine.EndToEnd.CompiledIxVMGuarded (compiledIxVM_guarded_withCap_133)
open Refine.EndToEnd.CompiledIxVMOuterE2E
  (ThreeStageOuterSpec outerTransparentImportedSpec outerTransparentNoFixedSpec
   jointOuterAdv jointOuterAdv_queryBound jointOuterAdv_queryCost_v6Single
   jointInnerAdv jointInnerAdv_queryBound jointInnerAdv_loadBounded
   threeStageJointExp prob_threeStageJoint_union_le prob_outerNoFixed_setup_eq
   outer124_add_aggr123_le
   OuterTiling2NarrowMirrorLenientHolds
   outerTiling2SingleSourceObsHolds_to_narrow_lenient
   outerTiling2MixedSourceObsHolds_to_narrow_lenient)

universe u

/-! ## Section 2: Fixed 19-Shape Aggregation E2E Capstones via `checkLinked` -/

/-- **`checkLinked`-driven fixed aggregation leaf soundness (`CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf`):**
zero `CertifiedBindings23Cert`, zero `BigBoundSoundRelative`, zero `hBound`. -/
theorem fixed_leaf_vset_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kb : ByteArray} {kA kV : Key} {sysV : System Goldilocks Digest} {idxV rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey kb = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {leafOd : Digest32Words} {leafNode : ByteNode}
    (hgates : LeafChildGates kA kV idxV kb leafOd leafNode)
    (hfit : leafNode.2.2.size < 2 ^ 40)
    (hknow : VmChildStatementWithCap rowCap kA kV sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
      idxV leafNode) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ d : Digest16, leafOd = digest32OfDigest8 d ∧ IxVMVSetFullLeafConclusion hΩ d := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    leaf_vset_of_fixed_leaf hΩ hProg hbV hkV hsV hdecV hfixedV hrootV hpinV hgates hfit hknow⟩

/-- **`checkLinked`-driven full 19-shape fixed aggregation E2E capstone (`fixed_aggr_vset_of_treeClosed`):**
connects the fused + stream-eliminated driver (`checkLinked l = true`), per-chip IxVM-C key pin,
and 19-shape `TreeClosed` witness directly to `TreeSummaryValid` and `IxVMVSetFullLeafConclusion hΩ dd`
on every reached leaf (including Shape-12 assembled range roots and Shape-17 dynamic links), with
zero `CertifiedBindings23Cert` / `BigBoundSoundRelative` / `hBound`. -/
theorem fixed_aggr_vset_of_treeClosed_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap rowCap kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- **Pinned `IxVM-C` dimensions specialization of `fixed_aggr_vset_of_treeClosed_of_checkLinked`:**
discharges `hClock`, `hDepthCap`, and `hHfuel` internally at `rowCap = 2^39`. -/
theorem fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
    {groupsV : List (String × List String)} {pCfg : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = .ok ⟨idV, pcV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap (2 ^ 39) kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields16_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_aggr_vset_of_treeClosed hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- **Deployed fixed observations + `checkLinked`-driven 19-shape `VSet.{u}` capstone:**
composes `observations_of_deployed_fixed` with `fixed_aggr_vset_of_treeClosed_of_checkLinked`
so any `TreeClosed` witness on the deployed fixed selector yields either a concrete BLAKE3
collision on `sum.hashed` or full `TreeSummaryValid` + `IxVMVSetFullLeafConclusion hΩ dd`
on every reached IxVM leaf. -/
theorem fixed_aggr_vset_of_deployed_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (log : Log ByteAns) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call MultiStark.F))),
      (∀ m, (read m).isSome = true → VerifiedNode idxA log m hvA hvV) ∧
      (∀ m, VerifiedNode idxA log m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Collision64 sum.hashed ∨
            (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
               VmChildStatementWithCap rowCap kA kV sysV
                 (FixedTables.fixedTrace sysV
                   (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
                 idxV lf.2 →
               ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  obtain ⟨read, traceOf, hSome, hVer, -⟩ :=
    observations_of_deployed_fixed hvA hvV P hchkA hsA linkA log
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    read, traceOf, hSome, hVer, fun hcl =>
      fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hcl⟩

/-- **`checkLinked`-driven outer-compact to fixed 19-shape aggregation E2E capstone
(`fixed_outer_aggr_of_known_target`):**
zero `CertifiedBindings23Cert`, zero `BigBoundSoundRelative`, zero `hBound`. -/
theorem fixed_outer_aggr_of_known_target_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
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
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap rowCap kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_outer_aggr_of_known_target hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV
      hstep hlen hcl hclosed⟩

/-- **Pinned `IxVM-C` dimensions specialization of `fixed_outer_aggr_of_known_target_of_checkLinked`.** -/
theorem fixed_outer_aggr_of_known_target_pinned_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
    {groupsV : List (String × List String)} {pCfg : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = .ok ⟨idV, pcV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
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
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap (2 ^ 39) kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields16_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_outer_aggr_of_known_target hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hstep hlen hcl hclosed⟩

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_leaf_vset_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_deployed_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_pinned_of_checkLinked

end Refine.EndToEnd.StreamDriverFixedE2E

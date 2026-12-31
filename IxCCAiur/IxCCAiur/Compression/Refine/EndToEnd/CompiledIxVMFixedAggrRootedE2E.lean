import IxCCAiur.Compression.Refine.Aggr.FixedTraversalRooted
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E

/-! # Rooted fixed-tree observations

The trace of the root is present and the summary covers the tree unless
a B2M16 prefix collision occurs. `CompiledIxVMFixedLegacy` contains the
separate applications to full-width VM leaf statements.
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

end Deployed

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.observations_of_deployed_fixed_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixed_rooted

end Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E

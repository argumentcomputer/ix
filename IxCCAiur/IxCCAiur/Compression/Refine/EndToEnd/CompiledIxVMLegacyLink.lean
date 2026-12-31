import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrChecks

/-! # Historical aggregate extraction and full-width VM claims

`CompiledIxVMAggrExtract` recovers a path to a ten-field VM row. Its caller
supplies the implication from `LeafFacts8WithCap` to the intended conclusion.
The separate `CompiledIxVMAggrE2E.PcdAggrTreeLeavesInPcd` premise compares the
low eight words of a full-width node. That node cannot be the ten-field row.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor8 ClaimsFor claimsFor8_disjoint_claimsFor)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)

/-- For each accepted child the historical tree supplies a path to an
eight-word digest. The same node cannot carry any v7 VM claim. -/
theorem legacy_path_excludes_v7
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {root : ByteNode} {depth : ℕ} {l : Log ByteAns}
    {ad dig : StarkWire.Digest32Words} {t : AggregatePure.AggrTreeWitness}
    {ap : AggregatePure.AllowedParams} {w : AggregatePure.ChildProofWitness}
    (paths : PcdAggrTreeLeavesInPcd8 kA kV idxV ch root depth l ad t)
    (used : AggregateSpec.TreeUsesChild t w)
    (accepted : AggregateSpec.ChildDigestAccepted 0 ap ad w dig) :
    ∃ (p : List ℕ) (n : ByteNode) (dd : Digest8),
      p.length ≤ depth ∧ nodeAt ch l root p = some n ∧
      IsVmNode kA kV n ∧ ClaimsFor8 idxV dd n.2.1 ∧ digest32OfDigest8 dd = dig ∧
      ∀ (idx : ℕ) (d : Digest16), ¬ ClaimsFor idx d n.2.1 := by
  obtain ⟨p, n, dd, bounded, atNode, vm, claims, eq⟩ := paths used accepted
  exact ⟨p, n, dd, bounded, atNode, vm, claims, eq,
    fun _ _ current => claimsFor8_disjoint_claimsFor claims current⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.legacy_path_excludes_v7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacy_path_excludes_v7

end Refine.EndToEnd.CompiledIxVMAggrExtract

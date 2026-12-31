import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E

/-! # Historical fixed-tree consumers

The fixed and rooted traversal theorems expose `LeafConcl` under an explicit
`hLeaf8` implication. The compiled stream artifact independently uses sixteen
words. A recorded leaf satisfying the historical size check has a disjoint ABI.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFixedAggrE2E

open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.IxVMBridge (Digest16 ClaimsFor)
open Refine.Aggr.FixedTraversal

/-- A valid legacy summary excludes full-width claims at every bounded leaf. -/
theorem legacy_summary_leaf_excludes_v7
    {s : Aiur.Generic.Source MultiStark.F} {kb vkA : ByteArray}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8} {sum : TreeSummary s}
    (valid : TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)
    {lf : StarkWire.Digest32Words × ByteNode} (member : lf ∈ sum.leaves)
    (fit : lf.2.2.2.size < 2 ^ 40) {idx : Nat} {d : Digest16} :
    ¬ ClaimsFor idx d lf.2.2.1 :=
  legacy_fixed_leaf_excludes_v7 (valid.1 lf member) fit

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedAggrE2E.legacy_summary_leaf_excludes_v7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacy_summary_leaf_excludes_v7

end Refine.EndToEnd.CompiledIxVMFixedAggrE2E

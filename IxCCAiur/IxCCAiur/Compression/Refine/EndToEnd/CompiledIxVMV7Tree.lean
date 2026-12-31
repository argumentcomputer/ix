import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMLeaf
import IxCCAiur.IxVM.V7LeafMemo
import Ix.Cert.Aggr.V7ReceiptLinks

/-! # Full-width compiled IxVM conclusions for v7 wraps and joins

Each leaf is checked with the VM key at the fixed entry. The supplied
vectorized execution must replay at that very row. Each other occurrence
is an observed entry of the checked aggregator, linked to its children by
their exact ordered decoder rows. Hiding is restricted to the terminal proof.

This is a deterministic statement given execution evidence. It does not
extract traces from a root proof, infer key provenance or establish the
set semantics of a join. It does not use the historical two-key decoder.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Refine.EndToEnd.CompiledIxVMV7Tree

open Aiur
open Ix.Cert.Aggr.V7Child
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor ClaimsFor8 claimFp)
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cert.ProgramBridge (CompiledCertOf CompiledVectorizedCertOf)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.V7VerifiedLeaf (digest Accepted Authenticated Applied)
open IxCCAiur.IxVM
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {s : Checked} {k : WrapKeys} {zk : Bool} {zkKey : ByteArray}
    {t : ReceiptTree} {claim : Ix.Claim} {env : ByteArray}

/-- For a given leaf the verifier, preamble, VM execution and address in
the claim store agree. The VSet consequences are the same ones used in
the compiled full-fidelity consumer. -/
def Leaf (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (k : WrapKeys) (claim : Ix.Claim)
    (env : ByteArray) : Prop :=
  Accepted k claim env ∧
  (∃ row, decodeClaims (ixvmClaimsBytes k.vmIdx.val claim) = some #[row] ∧
    bodyClaims false (env.extract 141 env.size) = some #[row] ∧
    row.size = 18 ∧ row.toList.map baseToFp = claimFp k.vmIdx.val (digest claim)) ∧
  (∀ i (old : Digest8), ¬ ClaimsFor8 i old (ixvmClaimsBytes k.vmIdx.val claim)) ∧
  (∀ i : EntryIndex, ∀ d : Digest16, ClaimsFor i.val d (ixvmClaimsBytes k.vmIdx.val claim) →
    i = k.vmIdx ∧ d = digest claim) ∧
  Authenticated claim ∧
  IxVMVSetFullLeafConclusion hΩ (digest claim) ∧
  IxVMCompiledSelfContainedFidelityVSet hΩ (digest claim)

/-- There is a real child at this position, not just a conditional
statement about the bytes a compatible child would have to carry. -/
theorem at_leaf (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap))
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {path : List Nat} (found : t.atPath path = some (.leaf claim env)) :
    Accepted k claim env ∧ Applied cap vcert.base env ∧ V7LeafMemo.MemoAt vcert cap claim := by
  obtain ⟨verified, replay⟩ := ReceiptTree.leaf_checked ok runs found
  exact ⟨verified, replay.applied root limit, (V7LeafMemo.replayed_iff verified root).mp replay⟩

/-- No path lookup or semantic hypothesis is required of the caller for
an occurrence selected from the in-order list. -/
theorem compiled_at_leaf (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap))
    (mem : (claim, env) ∈ t.leaves) :
    Leaf hΩ k claim env ∧ V7LeafMemo.MemoAt vcert cap claim ∧
    @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) (digest claim) := by
  let _inst := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨path, found⟩ := ReceiptTree.leaf_path mem
  obtain ⟨verified, applied, memo⟩ := at_leaf ok runs root limit found
  obtain ⟨row, wire, body, width, payload, disjoint⟩ := V7VerifiedLeaf.accepted_row verified
  obtain ⟨conclusion, auth⟩ := V7VerifiedLeaf.compiled Ix.Kernel.VSet.{u} program verified applied
  exact ⟨⟨verified, ⟨row, wire, body, width, payload⟩, disjoint,
    fun _ _ => V7VerifiedLeaf.wire_unique, auth,
    ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ conclusion,
    ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ conclusion⟩, memo, conclusion⟩

/-- The v7 consumer over all numbered paths and the ordered VM leaves.
Each leaf also has a bounded memo at the full host digest.
All child and terminal verification calls are performed by
`ReceiptTree.checkReceipts`. The premises for the compiled program,
bounds and source executions are separate from those checks.

The two-run conclusion applies to any two selected occurrences, including
different subtrees. Its own checks for a binding and typing claim and the
required set-theoretic hypothesis remain explicit. -/
theorem compiled_tree (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (checked : ReceiptTree.checkSource s = true)
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap)) :
    t.leaves ≠ [] ∧
    (∀ p x, t.atPath p = some x → ReceiptTree.Bound s k (p.isEmpty && zk) x) ∧
    (∀ p x, t.atPath p = some x → ∀ mode key wire,
      v7Backend.verifyV7Envelope mode key wire x.output.envelope = .ok () →
      (p.isEmpty && zk) = mode ∧ x.output.wire k = wire) ∧
    (∀ c e, (c, e) ∈ t.leaves → Leaf hΩ k c e ∧ V7LeafMemo.MemoAt vcert cap c) ∧
    (∀ b eb a ea, (b, eb) ∈ t.leaves → (a, ea) ∈ t.leaves →
      IxVMVSetFullTwoRunConclusion hΩ (digest a) (digest b)) ∧
    (∀ (statement proof : ByteArray), t.output = .recursive statement proof →
      ∀ (mode : Bool) (key allowed other : ByteArray) (idx : EntryIndex),
        v7Backend.verifyV7Envelope mode key (aggrClaimsBytes allowed idx.val other) proof = .ok () →
        zk = mode ∧ k.aggrIdx = idx ∧ Address.b2m16 k.allowed = Address.b2m16 allowed ∧
          Address.b2m16 statement = Address.b2m16 other) := by
  have allLeaves := fun c e (mem : (c, e) ∈ t.leaves) =>
    compiled_at_leaf hΩ program root limit ok runs mem
  refine ⟨t.hasLeaf, fun _ _ path => ReceiptTree.boundAt checked ok runs path,
    fun _ _ path _ _ _ other => ReceiptTree.wire_at ok runs path other,
    fun c e mem => ⟨(allLeaves c e mem).1, (allLeaves c e mem).2.1⟩, ?_, ?_⟩
  · intro b eb a ea hb ha
    exact ixvmVSetFullTwoRunConclusion_of_conclusions hΩ
      (allLeaves b eb hb).2.2 (allLeaves a ea ha).2.2
  · intro statement proof eq mode key allowed other idx another
    have verified := (ReceiptTree.checkedHere ok).2
    unfold ReceiptTree.verifyHere at verified
    rw [eq] at verified
    exact terminalBinding (k := k) (zk := zk) (zkKey := zkKey) (statement := statement)
      (idx' := idx) verified another

/-- info: 'Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_leaf

/-- info: 'Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_at_leaf

/-- info: 'Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_tree

end Refine.EndToEnd.CompiledIxVMV7Tree

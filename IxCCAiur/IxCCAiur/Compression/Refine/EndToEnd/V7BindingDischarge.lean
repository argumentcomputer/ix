import Ix.Cert.Aggr.V7DischargeReceipt
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMV7Tree

/-! # Full-width VM conclusions at a terminal binding discharge

The binding receipt in slot one is verified as a VM leaf. Each occurrence
under slot zero uses the same compiled program. The host statements agree
on the subject, binding and assumptions and use validator 4 then 3.
Execution evidence remains explicit for both slots and the final entry.
The resulting two-run statements retain all binding and typing conditions.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.EndToEnd.V7BindingDischarge

open Aiur
open Ix.Cert.Aggr.V7Child
open Ix.Cert.Aggr.V7Child.BindingDischarge (Subject)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxCCAiur.IxVM
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.V7VerifiedLeaf (digest)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMV7Tree (Leaf compiled_at_leaf compiled_tree)

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {s : Checked} {k : WrapKeys} {zk : Bool} {zkKey : ByteArray}
    {a : Subject} {t : ReceiptTree} {rhs : ByteArray} {r : EntryReceipt}

/-- The shape is 13 for a VM check and 14 for an aggregate check. The
actual public output has the check's unchanged context with its binding
discharged. The verified slot-one proof is used as the binding run for
each two-run result, even when the left subtree repeats a child. -/
theorem compiled (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    (sourceOk : BindingDischarge.checkSource s = true)
    (ok : BindingDischarge.check k zkKey zk a t rhs r = true)
    (entryRun : r.observed s k)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap))
    (bindingRun : V7LeafMemo.Replayed vcert callableId cap rhs) :
    BindingDischarge.Observed s k zk a t rhs r ∧
    v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val (a.checkEnv false).ser) r.envelope = .ok () ∧
    Leaf hΩ k a.role rhs ∧ V7LeafMemo.MemoAt vcert cap a.role ∧
    t.leaves ≠ [] ∧
    (∀ p child, t.atPath p = some child → ReceiptTree.Bound s k false child) ∧
    (∀ c e, (c, e) ∈ t.leaves → Leaf hΩ k c e ∧ V7LeafMemo.MemoAt vcert cap c ∧
      IxVMVSetFullTwoRunConclusion hΩ (digest c) (digest a.role)) := by
  obtain ⟨claims, left, right, terminal, _⟩ := BindingDischarge.verified ok
  have source' : ReceiptTree.checkSource s = true := (Bool.and_eq_true_iff.mp sourceOk).1
  obtain ⟨binding, memo, result⟩ := compiled_at_leaf (s := s) (t := .leaf a.role rhs)
    (claim := a.role) (env := rhs)
    hΩ program root limit right bindingRun List.mem_cons_self
  obtain ⟨nonempty, layers, _⟩ := compiled_tree hΩ source' program root limit left runs
  rw [claims.2.1] at terminal
  refine ⟨BindingDischarge.observed sourceOk entryRun ok, terminal, binding, memo, nonempty, ?_, ?_⟩
  · intro p child here
    simpa only [Bool.and_false] using layers p child here
  · intro c e member
    obtain ⟨leaf, opened, typing⟩ := compiled_at_leaf hΩ program root limit left runs member
    exact ⟨leaf, opened, ixvmVSetFullTwoRunConclusion_of_conclusions hΩ result typing⟩

/-- A one-leaf left subtree can contain arbitrary wrapper depth.
Every observed wrapper preserves the child's statement address. Neither
binary nor four-way joins can hide a second occurrence. -/
theorem single_digest {claim : Ix.Claim} {env : ByteArray}
    (only : t.leaves = [(claim, env)])
    (layers : ∀ p x, t.atPath p = some x → ReceiptTree.Bound s k false x) :
    digest claim = IxVM.Refinement.packDigest (Address.b2m16 t.output.statement) := by
  have positive (x : ReceiptTree) : 0 < x.leaves.length :=
    List.length_pos_of_ne_nil x.hasLeaf
  induction t with
  | leaf c e =>
    simp only [ReceiptTree.leaves, List.cons.injEq, Prod.mk.injEq] at only
    obtain ⟨⟨rfl, _⟩, _⟩ := only
    rfl
  | wrap receipt child ih =>
    have node := layers [] (.wrap receipt child) rfl
    rw [ReceiptTree.Bound] at node
    have sub : ∀ p x, child.atPath p = some x → ReceiptTree.Bound s k false x := by
      intro p x found
      exact layers (0 :: p) x (by simpa [ReceiptTree.atPath, ReceiptTree.children] using found)
    exact (ih only sub).trans (congrArg IxVM.Refinement.packDigest node.2.2.2)
  | pair _ l r _ _ =>
    have h := congrArg List.length only
    simp only [ReceiptTree.leaves, List.length_append, List.length_cons, List.length_nil] at h
    have ll := positive l
    have lr := positive r
    omega
  | quad _ l r _ _ _ _ _ _ =>
    have h := congrArg List.length only
    simp only [ReceiptTree.leaves, List.length_append, List.length_cons, List.length_nil] at h
    have ll := positive l
    have lr := positive r
    omega

/-- Both a direct CheckEnv and a wrapped single CheckEnv get the two-run
conclusion for the exact host statement and the slot-one binding. -/
theorem single_two_run (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    (sourceOk : BindingDischarge.checkSource s = true)
    (ok : BindingDischarge.check k zkKey zk a t rhs r = true)
    (entryRun : r.observed s k)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap))
    (bindingRun : V7LeafMemo.Replayed vcert callableId cap rhs)
    {claim : Ix.Claim} {env : ByteArray} (only : t.leaves = [(claim, env)]) :
    IxVMVSetFullTwoRunConclusion hΩ (digest (a.checkEnv true)) (digest a.role) := by
  obtain ⟨observed, _, _, _, _, layers, all⟩ :=
    compiled hΩ program root limit sourceOk ok entryRun runs bindingRun
  have pair := (all claim env (by rw [only]; exact List.mem_cons_self)).2.2
  have eq := single_digest only layers
  rw [observed.1.1] at eq
  have same : digest claim = digest (a.checkEnv true) := eq
  rw [← same]
  exact pair

/-- info: 'Refine.EndToEnd.V7BindingDischarge.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

/-- info: 'Refine.EndToEnd.V7BindingDischarge.single_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_digest

/-- info: 'Refine.EndToEnd.V7BindingDischarge.single_two_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_two_run

end Refine.EndToEnd.V7BindingDischarge

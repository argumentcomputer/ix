import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMV7Tree
import Ix.Cert.Aggr.V7ReceiptExtraction

/-! # Conditional coverage of checked v7 aggregation receipts

The outcome is the public pair (statement, envelope) returned by a named
algorithm. Verification uses the installed v7 backend on those exact bytes.
The conclusion requires a tree with the same root, real observations, and
a compiled VM result at each leaf. Its two-run consequences retain the
binding, typing and set-theoretic conditions of the VM theorem.

The probability statement uses the existing adaptive extraction theorem.
Local extraction, the correspondence between circuit openings and observed
calls, coverage of all requested queries and the model's soundness premise
are explicit. This theorem does not establish aggregate set semantics or
derive the approved key from the certified program.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 600

namespace Refine.EndToEnd.V7ExtractedTree

open Aiur
open Ix.Cert.Aggr.V7Child
open Ix.Cert.Aggr.RelativizedQrom
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMV7Tree (Leaf compiled_tree)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {s : Checked} {k : WrapKeys} {zk : Bool} {zkKey : ByteArray}

def Accepted (k : WrapKeys) (zkKey : ByteArray) (zk : Bool) (out : ByteArray × ByteArray) : Prop :=
  v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
    (aggrClaimsBytes k.allowed k.aggrIdx.val out.1) out.2 = .ok ()

/-- A verified root with a nonempty tree of compiled leaves. This is a
consequence of extraction. No witness or database occurs in the public
acceptance predicate. -/
def Covered (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vcert : CompiledVectorizedCertOf source entry id) (callableId : String → Nat) (cap : Nat)
    (s : Checked) (k : WrapKeys) (zkKey : ByteArray) (zk : Bool)
    (out : ByteArray × ByteArray) : Prop :=
  ∃ t : ReceiptTree, t.output = .recursive out.1 out.2 ∧
    t.checkReceipts k zkKey zk = true ∧
    t.Executions s k (V7LeafMemo.Replayed vcert callableId cap) ∧
    t.leaves ≠ [] ∧
    (∀ p x, t.atPath p = some x → ReceiptTree.Bound s k (p.isEmpty && zk) x) ∧
    (∀ p x, t.atPath p = some x → ∀ mode key wire,
      v7Backend.verifyV7Envelope mode key wire x.output.envelope = .ok () →
        (p.isEmpty && zk) = mode ∧ x.output.wire k = wire) ∧
    (∀ c e, (c, e) ∈ t.leaves → Leaf hΩ k c e ∧ V7LeafMemo.MemoAt vcert cap c) ∧
    (∀ b eb a ea, (b, eb) ∈ t.leaves → (a, ea) ∈ t.leaves →
      IxVMVSetFullTwoRunConclusion hΩ (V7VerifiedLeaf.digest a) (V7VerifiedLeaf.digest b))

/-- The checks in a reconstructed tree refer to the very same public input. -/
theorem covered_accepted {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}} {out : ByteArray × ByteArray}
    (h : Covered hΩ vcert callableId cap s k zkKey zk out) :
    Accepted k zkKey zk out := by
  obtain ⟨t, same, checked, _⟩ := h
  have verified := (ReceiptTree.checkedHere checked).2
  unfold ReceiptTree.verifyHere at verified
  rw [same] at verified
  exact verified

theorem of_receipts (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (checked : ReceiptTree.checkSource s = true)
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {out : ByteArray × ByteArray} {t : ReceiptTree}
    (same : t.output = .recursive out.1 out.2)
    (ok : t.checkReceipts k zkKey zk = true)
    (runs : t.Executions s k (V7LeafMemo.Replayed vcert callableId cap)) :
    Covered hΩ vcert callableId cap s k zkKey zk out := by
  obtain ⟨ne, bindings, wires, leaves, two, _⟩ :=
    compiled_tree hΩ checked program root limit ok runs
  exact ⟨t, same, ok, runs, ne, bindings, wires, leaves, two⟩

/-- Restrict a proof obligation to states with nonzero amplitude, keeping
the measured event itself unchanged. -/
private theorem on_support {S : Type*} [Fintype S] (ψ : QState S)
    {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    (implies : ∀ i, ψ i ≠ 0 → P i → Q i) :
    measProb P ψ ≤ measProb Q ψ := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hn : ψ i = 0
  · simp [proj, hn]
  by_cases hp : P i
  · simp [proj, hp, implies i hn hp]
  · simp [proj, hp]

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
  {N T : Type}

/-- A successful outer call with no compiled tree at that same statement
and envelope. The event depends only on the public output register. -/
def Missing (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vcert : CompiledVectorizedCertOf source entry id) (callableId : String → Nat) (cap : Nat)
    (s : Checked) (k : WrapKeys) (zkKey : ByteArray) (zk : Bool)
    (out : X × W → ByteArray × ByteArray) (i : COState (X × W) X Y) : Prop :=
  Accepted k zkKey zk (out i.1) ∧ ¬ Covered hΩ vcert callableId cap s k zkKey zk (out i.1)

/-- Both query accounting and the absence of truncated child lists are
required. A successfully read prefix is insufficient. -/
def Resolved (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (budget : V7VerifierQueryBudget) (rootOf : X × W → N) (d : Nat)
    (i : COState (X × W) X Y) : Prop :=
  DynamicTreeResolveAccounted next queries budget i.2 (rootOf i.1) d ∧
  ReceiptTree.Full (next i.2) (rootOf i.1) d

open scoped Classical in
/-- Transfer the adaptive bound to the absence of a compiled tree at
an accepted public output. The residual counts accepted outcomes with
an unrecorded or over-budget tree or an incomplete traversal. It cannot
be omitted without an additional proof. The second conclusion isolates
that obligation on the support of the same algorithm.

The correspondence and transcript hypotheses are local obligations on
the named extractor. No global tree or VM conclusion is assumed. -/
theorem compiled_aggregate
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (checked : ReceiptTree.checkSource s = true)
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261) (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ j, alg.oracleU j = compressedOracle V)
    {Q : ℕ} (bq : V7VerifierQueryBudget) (hN : Q + bq.total ≤ 2 ^ 128)
    (read : (X → Option Y) → N → Option T)
    (next : (X → Option Y) → N → List N)
    (queries : N → List (X × Y)) (valid : T → Prop)
    (key : N → Bool × PairChild) (project : T → ReceiptTree.Layer)
    (out : X × W → ByteArray × ByteArray) (rootOf : X × W → N) (d : Nat)
    (labels : ∀ a, key (rootOf a) = (zk, .recursive (out a).1 (out a).2))
    (readable : ∀ db n, (∀ p ∈ queries n, db p.1 = some p.2) → (read db n).isSome = true)
    (localOk : ∀ i : COState (X × W) X Y, runAlg alg (Q + bq.total) i ≠ 0 →
      Accepted k zkKey zk (out i.1) → Resolved next queries bq rootOf d i →
      ∀ n w, read i.2 n = some w → valid w →
        (project w).output = (key n).2 ∧ (next i.2 n).map key = (project w).slots ∧
        (project w).Evidence s k zkKey (V7LeafMemo.Replayed vcert callableId cap) (key n).1)
    (invalid : ∀ i : COState (X × W) X Y, runAlg alg (Q + bq.total) i ≠ 0 →
      Accepted k zkKey zk (out i.1) → Resolved next queries bq rootOf d i →
      ∀ n w, read i.2 n = some w → ¬ valid w →
        ∃ j, ∃ tr : Transcript Msg Chal j, j ≤ r ∧
          DbSupports decodeChal extractChal i.2 tr ∧ ¬ doomed j tr) :
    let ψ := runAlg alg (Q + bq.total)
    let bad := Missing hΩ vcert callableId cap s k zkKey zk out (Y := Y)
    let budget := ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2
    measProb bad ψ ≤ budget + measProb (fun i =>
      Accepted k zkKey zk (out i.1) ∧ ¬ Resolved next queries bq rootOf d i) ψ ∧
    ((∀ i, ψ i ≠ 0 → Accepted k zkKey zk (out i.1) → Resolved next queries bq rootOf d i) →
      measProb bad ψ ≤ budget ∧ measProb bad ψ < 1) := by
  intro ψ bad budget
  let eligible (i : COState (X × W) X Y) :=
    ψ i ≠ 0 ∧ Accepted k zkKey zk (out i.1) ∧ Resolved next queries bq rootOf d i
  let failed (i : COState (X × W) X Y) :=
    eligible i ∧ ¬ ∃ t : ExtractedTree T,
      extractFromDbGen read next i.2 (rootOf i.1) d = some t ∧ t.AllValid valid
  let residual (i : COState (X × W) X Y) :=
    Accepted k zkKey zk (out i.1) ∧ ¬ Resolved next queries bq rootOf d i
  have bound : measProb failed ψ ≤ budget ∧ measProb failed ψ < 1 :=
    v7_adaptive_multihop_qrom_128 hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract
      hV alg hO bq hN read next queries valid (fun i => rootOf i.1) d eligible
      (fun _ h => h.2.2.1) readable (fun i h => invalid i h.1 h.2.1 h.2.2)
  have step : ∀ i, ψ i ≠ 0 → bad i → Resolved next queries bq rootOf d i → failed i := by
    intro i live missing full
    refine ⟨⟨live, missing.1, full⟩, ?_⟩
    rintro ⟨rose, found, good⟩
    obtain ⟨t, _, same, ok, runs⟩ := ReceiptTree.fromExtraction key project
      (localOk i live missing.1 full) full.2 found good
    rw [labels] at same ok
    exact missing.2 (of_receipts hΩ checked program root limit same ok runs)
  constructor
  · have transfer : measProb bad ψ ≤ measProb (fun i => failed i ∨ residual i) ψ := by
      apply on_support
      intro i live missing
      by_cases full : Resolved next queries bq rootOf d i
      · exact Or.inl (step i live missing full)
      · exact Or.inr ⟨missing.1, full⟩
    exact transfer.trans ((measProb_or_le failed residual ψ).trans
      (add_le_add_left bound.1 _))
  · intro complete
    have transfer : measProb bad ψ ≤ measProb failed ψ :=
      on_support ψ fun i live missing => step i live missing (complete i live missing.1)
    exact ⟨transfer.trans bound.1, lt_of_le_of_lt transfer bound.2⟩

/-- info: 'Refine.EndToEnd.V7ExtractedTree.covered_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered_accepted

/-- info: 'Refine.EndToEnd.V7ExtractedTree.of_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_receipts

/-- info: 'Refine.EndToEnd.V7ExtractedTree.compiled_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_aggregate

end Refine.EndToEnd.V7ExtractedTree

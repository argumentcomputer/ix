import IxCCAiur.Compression.Refine.EndToEnd.V7ExtractedTree
import Ix.Cert.Aggr.V7ReceiptRequests
import Batteries.Tactic.OpenPrivate

/-! # Checked coverage of proposed v7 openings

The public output fixes the root and mode. Each opening determines its
immediate requests. Every slot, including a repeated child, has a distinct
position. The only database operation of the traversal is checking the
declared answers. A successful walk plus valid reached layers produces
a compiled tree. A rejected walk contributes its own probability term.

The proposal is untrusted. Proving that the actual extractor accounts for
its queries and supplies the local executions on the accepted route remains
a separate task. No proposition about a concrete hash follows from these
model assumptions alone.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 600

namespace Refine.EndToEnd.V7CheckedCoverage

open Aiur
open Ix.Cert.Aggr.V7Child
open Ix.Cert.Aggr.RelativizedQrom
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM
open Refine.EndToEnd.V7ExtractedTree (Accepted Covered Missing of_receipts)
open Ix.Cert.Aggr.V7Child.ReceiptTree (Request Reached walk)
open private Refine.EndToEnd.V7ExtractedTree.on_support from
  IxCCAiur.Compression.Refine.EndToEnd.V7ExtractedTree
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {s : Checked} {k : WrapKeys} {zk : Bool} {zkKey : ByteArray}

variable {X Y : Type*} {A : Type} [DecidableEq Y]

/-- A single occurrence with a missing local execution or failed local
checks. Only nodes reachable from the specified root are considered. -/
def InvalidAt (s : Checked) (k : WrapKeys) (zkKey : ByteArray)
    (vm : ByteArray → Prop) (p : Request.Plan A X Y) (n : Request A) : Prop :=
  ¬ (p.layer n).Evidence s k zkKey vm n.mode

theorem missing_occurrence
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (checked : ReceiptTree.checkSource s = true)
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {p : Request.Plan A X Y} {a : A} {out : ByteArray × ByteArray}
    {bq : V7VerifierQueryBudget} {db : X → Option Y} {d : Nat}
    {qs : List (X × Y)} {credit : Nat}
    (pass : walk p.next p.queries bq db (Request.root a zk out) d = some (qs, credit))
    (missing : ¬ Covered hΩ vcert callableId cap s k zkKey zk out) :
    ∃ n, Reached p.children (Request.root a zk out) n ∧
      InvalidAt s k zkKey (V7LeafMemo.Replayed vcert callableId cap) p n := by
  by_contra h
  have layers : ∀ n, Reached p.children (Request.root a zk out) n →
      (p.layer n).Evidence s k zkKey (V7LeafMemo.Replayed vcert callableId cap) n.mode := by
    intro n here
    by_contra bad
    exact h ⟨n, here, bad⟩
  obtain ⟨_, _, t, same, ok, runs⟩ := Request.of_walk pass layers
  exact missing (of_receipts hΩ checked program root limit same ok runs)

variable {W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

open scoped Classical in
/-- Apply the existing adaptive theorem to accepted public outputs without a
compiled receipt tree. An invalid local layer needs a supported transcript
only at a reached position, on a successful walk in the measured support.
A failure of the walk stays in the bound. -/
theorem checked_aggregate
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
    (p : Request.Plan A X Y) (context : X × W → A)
    (out : X × W → ByteArray × ByteArray) (d : Nat)
    (invalid : ∀ i : COState (X × W) X Y, runAlg alg (Q + bq.total) i ≠ 0 →
      Accepted k zkKey zk (out i.1) →
      ∀ qs credit, walk p.next p.queries bq i.2 (Request.root (context i.1) zk (out i.1)) d =
        some (qs, credit) →
      ∀ n, Reached p.children (Request.root (context i.1) zk (out i.1)) n →
        InvalidAt s k zkKey (V7LeafMemo.Replayed vcert callableId cap) p n →
        ∃ j, ∃ tr : Transcript Msg Chal j, j ≤ r ∧
          DbSupports decodeChal extractChal i.2 tr ∧ ¬ doomed j tr) :
    let ψ := runAlg alg (Q + bq.total)
    let bad := Missing hΩ vcert callableId cap s k zkKey zk out (Y := Y)
    let budget := ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2
    let inspect (i : COState (X × W) X Y) :=
      walk p.next p.queries bq i.2 (Request.root (context i.1) zk (out i.1)) d
    measProb bad ψ ≤ budget + measProb (fun i =>
      Accepted k zkKey zk (out i.1) ∧ inspect i = none) ψ ∧
    ((∀ i, ψ i ≠ 0 → Accepted k zkKey zk (out i.1) → (inspect i).isSome = true) →
      measProb bad ψ ≤ budget ∧ measProb bad ψ < 1) := by
  intro ψ bad budget inspect
  let start (i : COState (X × W) X Y) := Request.root (context i.1) zk (out i.1)
  let valid := Request.Valid s k zkKey (V7LeafMemo.Replayed vcert callableId cap)
  let eligible (i : COState (X × W) X Y) := ψ i ≠ 0 ∧ bad i ∧ (inspect i).isSome = true
  let failed (i : COState (X × W) X Y) :=
    eligible i ∧ ¬ ∃ rose, extractFromDbGen p.read p.next i.2 (start i) d = some rose ∧
      rose.AllValid valid
  have bound : measProb failed ψ ≤ budget ∧ measProb failed ψ < 1 := by
    refine v7_adaptive_multihop_qrom_128 hsound hε hε0 hε_v7 hnil decodeChal extractChal
      hExtract hV alg hO bq hN p.read p.next p.queries valid start d eligible
      (fun i h => ((ReceiptTree.walk_iff _ _ _ _ _ _).mp h.2.2).1) (Request.readable p) ?_
    intro i h _ _ _ _
    obtain ⟨⟨qs, credit⟩, pass⟩ := Option.isSome_iff_exists.mp h.2.2
    obtain ⟨n, here, gap⟩ :=
      missing_occurrence hΩ checked program root limit pass h.2.1.2
    exact invalid i h.1 h.2.1.1 qs credit pass n here gap
  have step : ∀ i, eligible i → failed i := by
    intro i h
    refine ⟨h, ?_⟩
    rintro ⟨rose, hit, good⟩
    have full := ((ReceiptTree.walk_iff _ _ _ _ _ _).mp h.2.2).2
    obtain ⟨t, _, same, ok, runs⟩ := Request.reconstructed full hit good
    exact h.2.1.2 (of_receipts hΩ checked program root limit same ok runs)
  let residual (i : COState (X × W) X Y) := Accepted k zkKey zk (out i.1) ∧ inspect i = none
  constructor
  · have transfer : measProb bad ψ ≤ measProb (fun i => failed i ∨ residual i) ψ := by
      apply Refine.EndToEnd.V7ExtractedTree.on_support
      intro i live missing
      cases h : inspect i with
      | none => exact Or.inr ⟨missing.1, h⟩
      | some r => exact Or.inl (step i ⟨live, missing, by rw [h]; rfl⟩)
    exact transfer.trans ((measProb_or_le failed residual ψ).trans (add_le_add_left bound.1 _))
  · intro complete
    have transfer : measProb bad ψ ≤ measProb failed ψ :=
      Refine.EndToEnd.V7ExtractedTree.on_support ψ fun i live missing => step i ⟨live, missing, complete i live missing.1⟩
    exact ⟨transfer.trans bound.1, lt_of_le_of_lt transfer bound.2⟩

/-- info: 'Refine.EndToEnd.V7CheckedCoverage.missing_occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missing_occurrence

/-- info: 'Refine.EndToEnd.V7CheckedCoverage.checked_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_aggregate

end Refine.EndToEnd.V7CheckedCoverage

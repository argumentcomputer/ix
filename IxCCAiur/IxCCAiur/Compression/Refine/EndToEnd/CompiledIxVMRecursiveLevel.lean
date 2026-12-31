import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveQrom

/-!
# Query accounting for eight linked outer proofs

Count the queries of the actual machine at each level. In particular, the
machine to which child soundness applies has run the extractor as well.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMRecursiveQrom

open Aiur Aiur.Generic Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Exec.Stark
open Ix.Cert.MultiStark Ix.Cert.MultiStarkRefinement
open Ix.Cert.ProgramBridge Ix.Cert.IxVMBridge Ix.Cert.Security
open IxCCAiur.IxVM.CompiledChain

noncomputable section

variable {G : Domain} {Q n : ℕ} {δ : ℝ}

/-- The machine, verifier, fixed-root and other shared key-generation queries
charged by the checked single-verifier theorem. -/
def Circuit.total (c : Circuit G) (q : ℕ) : ℕ :=
  q + c.nv + 2 * fixedRootQueries starkModel c.sys c.T + c.aux

theorem Circuit.loss_le (c : Circuit G) {q : ℕ} (h : c.total q ≤ n) :
    c.loss q ≤ (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 128) := by
  have hc : (c.total q : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  unfold Circuit.total at hc
  push_cast at hc
  unfold Circuit.loss
  rw [div_pow, show ((2 : ℝ) ^ 64) ^ 2 = 2 ^ 128 by rw [← pow_mul]]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (by positivity))
    (by positivity)

/-- The child machine has the parent query count plus the additional
extraction queries. Its own ceiling is enforced by the next step, or by
the leaf budget in the terminal theorem. -/
inductive UniformChain (n : ℕ) (δ : ℝ) (start : Statement G) (budget : ℕ) :
    Statement G → ℕ → ℕ → Prop
  | nil : UniformChain n δ start budget start budget 0
  | step {child : Statement G} {c : Circuit G} {q extra k : ℕ} {err : ℝ}
      (prev : UniformChain n δ start budget child (q + extra) k)
      (hop : Hop c) (rows : G.D → Rows)
      (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
      (cost : c.total q ≤ n)
      (know : ChildKnowledge (wrap c hop.key rows) child q (q + extra) err)
      (loss : err ≤ δ) :
      UniformChain n δ start budget (wrap c hop.key rows) q (k+1)

theorem UniformChain.bound {start last : Statement G} {budget k : ℕ}
    (chain : UniformChain n δ start budget last Q k) (cap : n ≤ 2 ^ 64) :
    ∃ ε, Chain start budget last Q k ε ∧
      ε ≤ (k : ℝ) * ((7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 128) + δ) := by
  induction chain with
  | nil => exact ⟨0, .nil, by simp⟩
  | @step child c q extra k err _ hop rows edge cost know loss ih =>
    obtain ⟨ε, prev, hε⟩ := ih
    refine ⟨_, .step prev hop rows edge (cost.trans cap) know, ?_⟩
    refine le_trans (add_le_add (c.loss_le cost) (add_le_add loss hε)) ?_
    push_cast
    exact le_of_eq (by ring)

/-- The bad event mentions the outer attempt alone. The nine verifier losses
include the leaf machine, after all eight extractions. The eight knowledge
errors include any hash substitution and binding losses. -/
theorem single_outer_ixvm_qrom_eight (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (shape : IxVm2p23_4096ShShape c.sys c.B)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (commit : c.sys.fri.commitPowBits ≤ G.width)
    (cap : n ≤ 2 ^ 64) (cost : c.total budget ≤ n)
    (d : Digest16) {last : Statement G}
    (chain : UniformChain n δ (leaf c key idx rowCap d) budget last Q 8)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 125) + 8 * δ := by
  obtain ⟨ε, ch, hε⟩ := chain.bound cap
  refine (single_outer_ixvm_qrom V c L prog unit fixed plain shape slots commit
    (cost.trans cap) d ch A).trans ?_
  refine le_trans (add_le_add hε (c.loss_le cost)) ?_
  push_cast
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
/-- At a total query ceiling of 2^62.5, the nine verifier terms leave
1/64 for all extraction and binding errors together. -/
theorem eight_hop_sub_one (queries : n ^ 2 ≤ 2 ^ 125) (err : δ < 1 / 512) :
    (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 125) + 8 * δ < 1 := by
  have h : (n : ℝ) ^ 2 / 2 ^ 125 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast queries
  linarith

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_eight

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eight_hop_sub_one

end

end Refine.EndToEnd.CompiledIxVMRecursiveQrom

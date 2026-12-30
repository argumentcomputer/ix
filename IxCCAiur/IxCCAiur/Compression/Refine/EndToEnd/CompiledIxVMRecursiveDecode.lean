import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveLevel

/-!
# Lower and upper bounds on one extraction step

The loss is at least the probability that the shared oracle admits no
matching child whatsoever. Every decoder of the measured parent proof gives
an upper bound. Its joint machine reuses the measurement, preserving the
parent marginal exactly without a second run or additional oracle queries.
-/
set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMRecursiveQrom

open Cryptix.CertiFRI.Qrom
open Refine.Outer

noncomputable section

variable {G : Domain} {q q' : ℕ} {δ : ℝ} {parent child : Statement G}

private theorem measured_mono {S : Type} [Fintype S] {P R : S → Prop}
    {dp : DecidablePred P} {dr : DecidablePred R} {ψ : QState S}
    (h : ∀ a, P a → R a) : measProb P ψ ≤ measProb R ψ := measProb_mono h ψ

def NeedsChild (parent child : Statement G) (H : G.H) (p : Attempt) : Prop :=
  parent.accepted H p ∧
  RecursionEntryMirrorLenient (keyDigest (child.vk (G.keygen.run H)))
    (rowsDigest (child.rows (G.keygen.run H)))

/-- Failure even with unlimited search after seeing the entire shared oracle. -/
def NoChild (parent child : Statement G) (H : G.H) (p : Attempt) : Prop :=
  NeedsChild parent child H p ∧ ¬ ∃ r, child.accepted H r

/-- A necessary lower bound independent of the extractor's query budget. -/
theorem ChildKnowledge.noChild_le (know : ChildKnowledge parent child q q' δ)
    (A : Machine G q) : A.prob (NoChild parent child) ≤ δ := by
  classical
  obtain ⟨B, out, marginal, miss⟩ := know A
  let := B.finite
  rw [marginal]
  refine le_trans ?_ miss
  unfold Machine.joint
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => measured_mono ?_
  intro a h
  exact ⟨h.1.1, h.1.2, fun acc => h.2 ⟨_, acc⟩⟩

/-- The decoder receives only public key generation output and the measured
parent proof. It has no access to the oracle or to an extra witness register. -/
def Machine.decode (A : Machine G q) (read : G.D → Attempt → Attempt) : Machine G q :=
  { A with output := fun d a => read d (A.output d a) }

theorem Machine.decode_marginal (A : Machine G q) (read : G.D → Attempt → Attempt)
    (P : G.H → Attempt → Prop) :
    A.prob P = (A.decode read).joint A.output (fun H p _ => P H p) := rfl

def DecodeMiss (parent child : Statement G) (read : G.D → Attempt → Attempt)
    (H : G.H) (p : Attempt) : Prop :=
  NeedsChild parent child H p ∧ ¬ child.accepted H (read (G.keygen.run H) p)

/-- An ordinary classical postprocessing function suffices if its measured
failure probability is bounded. There is no joint-machine premise. -/
theorem ChildKnowledge.of_decode
    (h : ∀ A : Machine G q, ∃ read, A.prob (DecodeMiss parent child read) ≤ δ) :
    ChildKnowledge parent child q q δ := by
  classical
  intro A
  obtain ⟨read, risk⟩ := h A
  refine ⟨A.decode read, A.output, A.decode_marginal read, ?_⟩
  let := A.finite
  refine le_trans ?_ risk
  unfold Machine.joint Machine.prob
  dsimp only [Machine.decode]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => measured_mono ?_
  intro a h
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- A single candidate for all compatible oracles. A child existing separately
for each oracle would permit the candidate to depend on hidden information. -/
def PublicChild (parent child : Statement G) (d : G.D) (p : Attempt) : Prop :=
  ∃ r, ∀ H : G.H, G.keygen.run H = d → NeedsChild parent child H p → child.accepted H r

def Ambiguous (parent child : Statement G) (H : G.H) (p : Attempt) : Prop :=
  NeedsChild parent child H p ∧ (∃ r, child.accepted H r) ∧
    ¬ PublicChild parent child (G.keygen.run H) p

/-- Select one candidate per public observation. The query model allows
arbitrary classical output maps, so choice here makes no efficiency claim.
The first term is necessary even for an extractor with more queries. The
second pays for incompatible observations under different shared oracles. -/
theorem public_decoder (parent child : Statement G) :
    ∃ read, ∀ q, ∀ A : Machine G q, A.prob (DecodeMiss parent child read) ≤
      A.prob (NoChild parent child) + A.prob (Ambiguous parent child) := by
  classical
  let read := fun d p => if h : PublicChild parent child d p then h.choose else p
  refine ⟨read, ?_⟩
  intro q A
  refine A.split _ _ _ ?_
  intro H p h
  by_cases ex : ∃ r, child.accepted H r
  · refine .inr ⟨h.1, ex, ?_⟩
    intro uniform
    apply h.2
    simp only [read, dite_eq_left uniform]
    exact uniform.choose_spec H rfl h.1
  · exact .inl ⟨h.1, ex⟩

theorem ChildKnowledge.of_public {ε : ℝ}
    (blocked : ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ)
    (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous parent child) ≤ ε) :
    ChildKnowledge parent child q q (δ + ε) := by
  obtain ⟨read, risk⟩ := public_decoder parent child
  exact ChildKnowledge.of_decode fun A =>
    ⟨read, (risk q A).trans (add_le_add (blocked A) (ambiguous A))⟩

/-- If every successful parent observation admitting a child has a common
candidate, the necessary lower bound is tight with no additional queries. -/
theorem ChildKnowledge.iff_of_public
    (common : ∀ H p, NeedsChild parent child H p → (∃ r, child.accepted H r) →
      PublicChild parent child (G.keygen.run H) p) :
    ChildKnowledge parent child q q δ ↔
      ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ := by
  classical
  refine ⟨fun h => h.noChild_le, fun blocked => ?_⟩
  have h : ∀ A : Machine G q, A.prob (Ambiguous parent child) ≤ 0 := by
    intro A
    have he : Ambiguous parent child = fun _ _ => False := by
      funext H p
      apply propext
      exact ⟨fun e => e.2.2 (common H p e.1 e.2.1), False.elim⟩
    rw [he]
    let := A.finite
    unfold Machine.prob
    simp only [measProb, sqNorm, proj, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, mul_zero, le_refl]
  simpa only [add_zero] using ChildKnowledge.of_public blocked h

/-- Apply the measured-output construction to the very same hops used by
`single_outer_ixvm_qrom_eight`. No child proof is appended to the adversary's
output, and the child machine is charged exactly the parent's query count. -/
theorem UniformChain.step_of_public {n budget k : ℕ} {κ ε : ℝ} {start : Statement G}
    {c : Circuit G}
    (prev : UniformChain n κ start budget child q k)
    (hop : Hop c) (rows : G.D → Rows)
    (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
    (cost : c.total q ≤ n)
    (blocked : ∀ A : Machine G q, A.prob (NoChild (wrap c hop.key rows) child) ≤ δ)
    (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous (wrap c hop.key rows) child) ≤ ε)
    (loss : δ + ε ≤ κ) :
    UniformChain n κ start budget (wrap c hop.key rows) q (k+1) :=
  .step (extra := 0) prev hop rows edge cost (ChildKnowledge.of_public blocked ambiguous) loss

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_decoder

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildKnowledge.noChild_le

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildKnowledge.iff_of_public

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UniformChain.step_of_public

end
end Refine.EndToEnd.CompiledIxVMRecursiveQrom

import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveDecode

/-! # Optimal classical decoding of one measured outer proof

With a fixed adversary, only finitely many shared oracles and final
measurement outcomes contribute to the error. The attempt type and public
key-generation output type need not be finite.
-/
set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMRecursiveQrom

open Cryptix.CertiFRI.Qrom
open Refine.Outer

noncomputable section

variable {G : Domain} {q : ℕ} {parent child : Statement G}

/-- A single answer works for every compatible oracle that has *some*
answer. Impossible oracles have already incurred the necessary NoChild loss,
so they must not prevent recovery of the remaining observations. -/
def FeasibleChoice (parent child : Statement G) (d : G.D) (p : Attempt) : Prop :=
  ∃ r, ∀ H : G.H, G.keygen.run H = d → NeedsChild parent child H p →
    (∃ s, child.accepted H s) → child.accepted H r

def Conflict (parent child : Statement G) (H : G.H) (p : Attempt) : Prop :=
  NeedsChild parent child H p ∧ (∃ r, child.accepted H r) ∧
    ¬ FeasibleChoice parent child (G.keygen.run H) p

theorem conflict_le (A : Machine G q) (parent child : Statement G) :
    A.prob (Conflict parent child) ≤ A.prob (Ambiguous parent child) := by
  classical
  let := A.finite
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    measProb_mono (fun a h => ?_) _) (by positivity)
  refine ⟨h.1, h.2.1, ?_⟩
  rintro ⟨r, hr⟩
  exact h.2.2 ⟨r, fun K k he _ => hr K k he⟩

/-- The attainable errors form a finite set, even though a decoder can
return an unbounded proof. Each error depends only on a Boolean event in
the finite joint space of oracles and measurement outcomes. -/
theorem Machine.best_decoder (A : Machine G q) (parent child : Statement G) :
    ∃ read, ∀ other, A.prob (DecodeMiss parent child read) ≤
      A.prob (DecodeMiss parent child other) := by
  classical
  let := A.finite
  let weight (mask : G.H → G.Space A.W → Prop) : ℝ :=
    (1 / (Fintype.card G.H : ℝ)) * ∑ H : G.H,
      measProb (mask H)
        (runWithOracle H (A.U (G.keygen.run H)) (permOracleV pinnedOpY) A.ψ q)
  let risk := fun read => A.prob (DecodeMiss parent child read)
  have fin : (Set.range risk).Finite := by
    refine (Set.finite_range weight).subset ?_
    rintro _ ⟨read, rfl⟩
    exact ⟨fun H a => DecodeMiss parent child read H (A.output (G.keygen.run H) a), rfl⟩
  let s := fin.toFinset
  have mem (r) : risk r ∈ s := fin.mem_toFinset.mpr ⟨r, rfl⟩
  obtain ⟨v, hv, least⟩ := Finset.exists_min_image s id
    ⟨_, mem (fun _ p => p)⟩
  obtain ⟨read, rfl⟩ := fin.mem_toFinset.mp hv
  exact ⟨read, fun other => least _ (mem other)⟩

private theorem prob_partition (A : Machine G q) (P R S : G.H → Attempt → Prop)
    (h : ∀ H p, P H p ↔ R H p ∨ S H p)
    (disj : ∀ H p, R H p → S H p → False) :
    A.prob P = A.prob R + A.prob S := by
  classical
  let := A.finite
  unfold Machine.prob
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold measProb sqNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold proj
  split_ifs <;> simp_all

/-- The portion of ambiguous outcomes recovered by one public guess. -/
def Recovered (parent child : Statement G) (guess : G.D → Attempt → Attempt)
    (H : G.H) (p : Attempt) : Prop :=
  Conflict parent child H p ∧ child.accepted H (guess (G.keygen.run H) p)

/-- An optimal decoder saves at least the entire mass recovered by any
given guess. It can always use the common candidate on unambiguous inputs. -/
theorem Machine.best_decoder_saves (A : Machine G q) (parent child : Statement G) :
    ∃ read, ∀ guess, A.prob (DecodeMiss parent child read) +
      A.prob (Recovered parent child guess) ≤
      A.prob (NoChild parent child) + A.prob (Conflict parent child) := by
  classical
  obtain ⟨read, best⟩ := A.best_decoder parent child
  refine ⟨read, fun guess => ?_⟩
  let fix := fun d p => if h : FeasibleChoice parent child d p then h.choose else guess d p
  let left := fun H p => Conflict parent child H p ∧
    ¬ child.accepted H (guess (G.keygen.run H) p)
  have partition : A.prob (Conflict parent child) =
      A.prob left + A.prob (Recovered parent child guess) := by
    apply prob_partition
    · intro H p
      unfold left Recovered
      tauto
    · exact fun _ _ h r => h.2 r.2
  rw [partition, ← add_assoc]
  refine add_le_add_left ((best fix).trans (A.split _ _ _ ?_)) _
  intro H p h
  by_cases ex : ∃ r, child.accepted H r
  · have bad : ¬ FeasibleChoice parent child (G.keygen.run H) p := by
      intro ok
      apply h.2
      simp only [fix, dite_eq_left ok]
      exact ok.choose_spec H rfl h.1 ex
    refine .inr ⟨⟨h.1, ex, bad⟩, ?_⟩
    simpa only [fix, dite_eq_right bad] using h.2
  · exact .inl ⟨h.1, ex⟩

/-- The saved term is exact. On the same oracle and measurement outcomes,
an optimal decoder maximizes recovery of the ambiguous mass. In particular
the two previous upper bounds need not be paid in full. -/
theorem Machine.exact_decoder (A : Machine G q) (parent child : Statement G) :
    ∃ read,
      A.prob (DecodeMiss parent child read) + A.prob (Recovered parent child read) =
        A.prob (NoChild parent child) + A.prob (Conflict parent child) ∧
      ∀ other, A.prob (DecodeMiss parent child read) ≤ A.prob (DecodeMiss parent child other) ∧
        A.prob (Recovered parent child other) ≤ A.prob (Recovered parent child read) := by
  classical
  have lower (read) : A.prob (NoChild parent child) + A.prob (Conflict parent child) ≤
      A.prob (DecodeMiss parent child read) + A.prob (Recovered parent child read) := by
    let E := fun H p => NoChild parent child H p ∨ Conflict parent child H p
    have part : A.prob E =
        A.prob (NoChild parent child) + A.prob (Conflict parent child) :=
      prob_partition A E _ _ (fun _ _ => Iff.rfl) (fun _ _ x y => x.2 y.2.1)
    rw [← part]
    refine A.split _ _ _ ?_
    rintro H p (h | h)
    · exact .inl ⟨h.1, fun hp => h.2 ⟨_, hp⟩⟩
    · by_cases ok : child.accepted H (read (G.keygen.run H) p)
      · exact .inr ⟨h, ok⟩
      · exact .inl ⟨h.1, ok⟩
  obtain ⟨read, save⟩ := A.best_decoder_saves parent child
  have eq := le_antisymm (save read) (lower read)
  refine ⟨read, eq, fun other => ?_⟩
  exact ⟨le_of_add_le_add_right ((save other).trans (lower other)),
    le_of_add_le_add_left ((save other).trans eq.ge)⟩

private theorem prob_cover (A : Machine G q) {ι : Type} [Fintype ι]
    (P : G.H → Attempt → Prop) (R : ι → G.H → Attempt → Prop)
    (cover : ∀ H p, P H p → ∃ i, R i H p) : A.prob P ≤ ∑ i, A.prob (R i) := by
  classical
  let := A.finite
  unfold Machine.prob
  rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  unfold measProb sqNorm
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_le_sum fun a _ => ?_
  let p := A.output (G.keygen.run H) a
  by_cases h : P H p
  · obtain ⟨i, hi⟩ := cover H p h
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    unfold p at h hi
    simp [proj, h, hi]
  · unfold p at h
    simp only [proj, h, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Average over any finite menu of guesses covering all ambiguous
observations. This chooses one deterministic decoder for the given machine.
No randomized mixture or query to the hidden oracle is needed. -/
theorem Machine.cover_decoder (A : Machine G q) (parent child : Statement G)
    {ι : Type} [Fintype ι] [Nonempty ι] (menu : ι → G.D → Attempt → Attempt)
    (cover : ∀ H p, Conflict parent child H p →
      ∃ i, child.accepted H (menu i (G.keygen.run H) p)) :
    ∃ read, A.prob (DecodeMiss parent child read) ≤
      A.prob (NoChild parent child) +
        (1 - 1 / Fintype.card ι : ℝ) * A.prob (Conflict parent child) := by
  classical
  obtain ⟨read, best⟩ := A.best_decoder_saves parent child
  refine ⟨read, ?_⟩
  have h := prob_cover A (Conflict parent child)
    (fun i => Recovered parent child (menu i)) (fun H p hp => by
      obtain ⟨i, hi⟩ := cover H p hp
      exact ⟨i, hp, hi⟩)
  have tot := Finset.sum_le_sum (s := Finset.univ) fun i _ => best (menu i)
  rw [Finset.sum_add_distrib] at tot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tot
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sub_mul, one_mul, one_div, ← div_eq_inv_mul]
  rw [← add_sub_assoc, le_sub_comm, div_le_iff₀ pos]
  linarith

/-- A menu need only cover ambiguous successes. Impossible children are
charged separately, so those oracles never force an extra candidate. -/
def Covers (parent child : Statement G) (m : ℕ) : Prop :=
  0 < m ∧ ∃ menu : Fin m → G.D → Attempt → Attempt,
    ∀ H p, Conflict parent child H p →
      ∃ i, child.accepted H (menu i (G.keygen.run H) p)

/-- One candidate per possible oracle always suffices. The list is chosen
in advance. Its indices do not reveal which oracle was sampled. -/
theorem Covers.oracles (parent child : Statement G) :
    Covers parent child (Fintype.card G.H) := by
  classical
  let guess := fun (H : G.H) (p : Attempt) =>
    if ex : ∃ r, child.accepted H r then ex.choose else p
  let e := Fintype.equivFin G.H
  refine ⟨Fintype.card_pos, fun i _ p => guess (e.symm i) p, ?_⟩
  intro H p h
  refine ⟨e H, ?_⟩
  simp only [e.symm_apply_apply, guess, dite_eq_left h.2.1]
  exact h.2.1.choose_spec

/-- Smallest positive number of simultaneous guesses as a function of
the public key-generation output and measured attempt. -/
def menuSize (parent child : Statement G) : ℕ := by
  classical
  exact Nat.find (show ∃ m, Covers parent child m from ⟨_, Covers.oracles parent child⟩)

theorem menuSize_spec (parent child : Statement G) :
    Covers parent child (menuSize parent child) := by
  classical
  unfold menuSize
  exact Nat.find_spec _

theorem menuSize_le {m : ℕ} (h : Covers parent child m) : menuSize parent child ≤ m := by
  classical
  unfold menuSize
  exact Nat.find_min' _ h

/-- A singleton menu suffices exactly when every public observation
admits a common answer on its feasible part. -/
theorem menuSize_one_iff (parent child : Statement G) :
    menuSize parent child = 1 ↔ ∀ d p, FeasibleChoice parent child d p := by
  classical
  have spec := menuSize_spec parent child
  constructor
  · intro one d p
    rw [one] at spec
    obtain ⟨_, menu, cover⟩ := spec
    by_contra bad
    apply bad
    refine ⟨menu 0 d p, ?_⟩
    rintro H rfl needs ex
    obtain ⟨i, hi⟩ := cover H p ⟨needs, ex, bad⟩
    simpa only [Subsingleton.elim i 0] using hi
  · intro common
    apply le_antisymm _ spec.1
    exact menuSize_le ⟨by decide, (fun _ _ p => p),
      fun _ _ h => (h.2.2 (common _ _)).elim⟩

/-- Guaranteed fraction of the ambiguity allowance left after decoding.
It vanishes for a singleton menu. The universal saving can be tiny when
no better cover than the oracle space is known. -/
def ambiguityFactor (parent child : Statement G) : ℝ :=
  1 - 1 / (menuSize parent child : ℝ)

theorem ambiguityFactor_bounds (parent child : Statement G) :
    0 ≤ ambiguityFactor parent child ∧
    ambiguityFactor parent child ≤ 1 - 1 / (Fintype.card G.H : ℝ) ∧
    ambiguityFactor parent child < 1 := by
  have hm : (1 : ℝ) ≤ menuSize parent child := by
    exact_mod_cast (menuSize_spec parent child).1
  have pos : 0 < (menuSize parent child : ℝ) := by linarith
  have hc : (menuSize parent child : ℝ) ≤ Fintype.card G.H := by
    exact_mod_cast menuSize_le (Covers.oracles parent child)
  unfold ambiguityFactor
  refine ⟨sub_nonneg.mpr ?_, sub_le_sub_left (one_div_le_one_div_of_le pos hc) _, ?_⟩
  · simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hm
  · exact sub_lt_self _ (by positivity)

/-- Minimize the menu size without additional assumptions on the circuits
or on the oracle. The decoder can depend on the adversary, as allowed by
`ChildKnowledge`, but sees only public data and the measured parent. -/
theorem Machine.minimum_cover (A : Machine G q) (parent child : Statement G) :
    ∃ read, A.prob (DecodeMiss parent child read) ≤
      A.prob (NoChild parent child) +
        ambiguityFactor parent child * A.prob (Conflict parent child) := by
  obtain ⟨pos, menu, cover⟩ := menuSize_spec parent child
  let : Nonempty (Fin (menuSize parent child)) := ⟨⟨0, pos⟩⟩
  simpa only [Fintype.card_fin, ambiguityFactor] using A.cover_decoder parent child menu cover

/-- Charge only conflicts among feasible oracles. -/
theorem ChildKnowledge.of_conflict_cover {δ ε : ℝ}
    (blocked : ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ)
    (conflict : ∀ A : Machine G q, A.prob (Conflict parent child) ≤ ε) :
    ChildKnowledge parent child q q (δ + ambiguityFactor parent child * ε) := by
  refine ChildKnowledge.of_decode fun A => ?_
  obtain ⟨read, h⟩ := A.minimum_cover parent child
  refine ⟨read, h.trans <| add_le_add (blocked A) ?_⟩
  exact mul_le_mul_of_nonneg_left (conflict A) (ambiguityFactor_bounds parent child).1

/-- The hypotheses are those of `ChildKnowledge.of_public`. For positive
ambiguity allowance the resulting error bound is strictly smaller. -/
theorem ChildKnowledge.of_minimum_cover {δ ε : ℝ}
    (blocked : ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ)
    (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous parent child) ≤ ε) :
    ChildKnowledge parent child q q (δ + ambiguityFactor parent child * ε) :=
  ChildKnowledge.of_conflict_cover blocked fun A =>
    (conflict_le A parent child).trans (ambiguous A)

/-- The no-child lower bound is attained whenever a common answer exists
on the feasible part of each observation. This allows valid and impossible
oracles with exactly the same public key and parent proof. -/
theorem ChildKnowledge.iff_of_feasible_choice {δ : ℝ}
    (common : ∀ d p, FeasibleChoice parent child d p) :
    ChildKnowledge parent child q q δ ↔
      ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ := by
  classical
  refine ⟨fun h => h.noChild_le, fun blocked => ?_⟩
  refine ChildKnowledge.of_decode fun A => ⟨fun d p => (common d p).choose, ?_⟩
  let := A.finite
  refine le_trans ?_ (blocked A)
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    measProb_mono (fun a h => ?_) _) (by positivity)
  exact ⟨h.1, fun ex => h.2 ((common _ _).choose_spec H rfl h.1 ex)⟩

theorem Machine.prob_le_one (A : Machine G q) (P : G.H → Attempt → Prop) :
    A.prob P ≤ 1 := by
  classical
  let := A.finite
  have norm (H : G.H) (n : ℕ) :
      IsUnitState (runWithOracle H (A.U (G.keygen.run H)) (permOracleV pinnedOpY) A.ψ n) := by
    induction n with
    | zero => exact A.unit
    | succ n ih =>
      let ψ := A.U (G.keygen.run H) n
        (runWithOracle H (A.U (G.keygen.run H)) (permOracleV pinnedOpY) A.ψ n)
      have hψ : IsUnitState ψ := (A.unitary _ n).preserve_unit ih
      apply Eq.trans _ hψ
      unfold sqNorm
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (isUnitary_permOracleV pinnedOpY x (H x)).preserve_sqNorm (fun w => ψ (x,w))
  unfold Machine.prob
  have hc : (Fintype.card G.H : ℝ) ≠ 0 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun H _ => measProb_le_one _ (norm H q)) (by positivity)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hc]

/-- No ambiguity premise is required for this weaker estimate. For a
necessary no-child allowance below one, the resulting loss is below one. -/
theorem ChildKnowledge.of_noChild {δ : ℝ}
    (blocked : ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ) :
    ChildKnowledge parent child q q
      (ambiguityFactor parent child + (1 - ambiguityFactor parent child) * δ) := by
  refine ChildKnowledge.of_decode fun A => ?_
  obtain ⟨read, h⟩ := A.minimum_cover parent child
  let E := fun H p => NoChild parent child H p ∨ Conflict parent child H p
  have part : A.prob E = A.prob (NoChild parent child) + A.prob (Conflict parent child) :=
    prob_partition A E _ _ (fun _ _ => Iff.rfl) (fun _ _ x y => x.2 y.2.1)
  have hm := A.prob_le_one E
  rw [part] at hm
  refine ⟨read, h.trans ?_⟩
  obtain ⟨pos, _, lt⟩ := ambiguityFactor_bounds parent child
  linarith only [mul_le_mul_of_nonneg_left hm pos,
    mul_le_mul_of_nonneg_left (blocked A) (sub_nonneg.mpr lt.le)]


/-- Extend the single-output eight-hop theorem's chain at the parent's
query count. The choice is classical postprocessing of the same sample. -/
theorem UniformChain.step_of_minimum_cover {n budget k : ℕ} {κ δ ε : ℝ} {start : Statement G}
    {c : Circuit G}
    (prev : UniformChain n κ start budget child q k)
    (hop : Hop c) (rows : G.D → Rows)
    (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
    (cost : c.total q ≤ n)
    (blocked : ∀ A : Machine G q, A.prob (NoChild (wrap c hop.key rows) child) ≤ δ)
    (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous (wrap c hop.key rows) child) ≤ ε)
    (loss : δ + ambiguityFactor (wrap c hop.key rows) child * ε ≤ κ) :
    UniformChain n κ start budget (wrap c hop.key rows) q (k+1) :=
  .step (extra := 0) prev hop rows edge cost
    (ChildKnowledge.of_minimum_cover blocked ambiguous) loss

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildKnowledge.of_noChild

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Machine.exact_decoder

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Machine.minimum_cover

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms menuSize_one_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ambiguityFactor_bounds

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildKnowledge.iff_of_feasible_choice

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UniformChain.step_of_minimum_cover

end
end Refine.EndToEnd.CompiledIxVMRecursiveQrom

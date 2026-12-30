import Ix.Cert.MultiStark.KeyGraph
import Ix.Cert.MultiStark.GraphAirBridge

/-! # The key graph compiler preserves the meaning of the lowered expressions

The semantic theorem of `KeyGraph`: for every commutative ring `R`, ring homomorphism
`embed : G →+* R` and row valuation `v`, every node id the compiler returns for an expression
`e` sweeps to the value of `e.map embed` on `v` (`compileExpr_sound`). From it:

* the lookups of `compileGraph` sweep, in input order, to the values of the input lookups
  (`compileGraph_lookups`);
* all canonical roots of `compileGraph` vanish iff all input constraints vanish
  (`compileGraph_zeros`).

The invariant carried through compilation (`Inv`) is that the node vector is topologically
ordered (every operand precedes its node) and that each node's swept value is the node's
evaluation on the swept values (`Sem`). Every compiler step either leaves the vector unchanged or
appends one node whose operands are earlier nodes, so the vector only grows by extension
(`ArrayPrefix`), and values of earlier nodes never change (`getD_sweep_prefix`).
-/

namespace Ix.Cert.MultiStark.KeyGraph

open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

section Sem

variable {G : Type} [CommRing G] [DecidableEq G] [Hashable G]
variable {R : Type} [CommRing R] (embed : G →+* R) (v : RowValues R)

/-- The operands of a node precede position `i`. -/
def ChildrenLt : Node G → Nat → Prop
  | .add a b, i | .sub a b, i | .mul a b, i => a < i ∧ b < i
  | .neg a, i => a < i
  | _, _ => True

/-- Every operand precedes its node. -/
def Topo (nodes : Array (Node G)) : Prop :=
  ∀ i (h : i < nodes.size), ChildrenLt nodes[i] i

/-- The swept value of node `i`. -/
abbrev den (nodes : Array (Node G)) (i : Nat) : R := (sweep embed nodes v).getD i 0

/-- Each node sweeps to its own evaluation on the swept values. -/
def SemOk (nodes : Array (Node G)) : Prop :=
  ∀ i (h : i < nodes.size), den embed v nodes i = nodeVal embed v (sweep embed nodes v) nodes[i]

/-- The compiler invariant. -/
def Inv (nodes : Array (Node G)) : Prop := Topo nodes ∧ SemOk embed v nodes

omit [CommRing G] [DecidableEq G] [Hashable G] in
theorem ChildrenLt.mono {n : Node G} {i j : Nat} (h : ChildrenLt n i) (hij : i ≤ j) :
    ChildrenLt n j := by
  cases n <;> simp only [ChildrenLt] at h ⊢ <;> omega

omit [DecidableEq G] [Hashable G] in
/-- Evaluation of a node only reads its operands. -/
theorem nodeVal_congr {n : Node G} {k : Nat} (hn : ChildrenLt n k) {b₁ b₂ : Array R}
    (hb : ∀ c < k, b₁.getD c 0 = b₂.getD c 0) :
    nodeVal embed v b₁ n = nodeVal embed v b₂ n := by
  cases n <;> simp only [ChildrenLt] at hn <;> simp only [nodeVal]
  all_goals first
    | rfl
    | rw [hb _ hn.1, hb _ hn.2]
    | rw [hb _ hn]

omit [DecidableEq G] [Hashable G] in
theorem den_prefix {a b : Array (Node G)} (h : ArrayPrefix a b) {i : Nat} (hi : i < a.size) :
    den embed v b i = den embed v a i :=
  getD_sweep_prefix embed h v hi

omit [DecidableEq G] [Hashable G] in
theorem inv_empty : Inv embed v (#[] : Array (Node G)) :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

omit [DecidableEq G] [Hashable G] in
theorem inv_push {nodes : Array (Node G)} (hinv : Inv embed v nodes) {n : Node G}
    (hn : ChildrenLt n nodes.size) : Inv embed v (nodes.push n) := by
  obtain ⟨htopo, hsem⟩ := hinv
  have hpre : ArrayPrefix nodes (nodes.push n) := ArrayPrefix.push nodes n
  have hagree : ∀ c < nodes.size,
      (sweep embed nodes v).getD c 0 = (sweep embed (nodes.push n) v).getD c 0 :=
    fun c hc => (den_prefix embed v hpre hc).symm
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [Array.size_push] at hi
    by_cases hlt : i < nodes.size
    · rw [Array.getElem_push_lt hlt]; exact htopo i hlt
    · have : i = nodes.size := by omega
      subst this
      rw [Array.getElem_push_eq]; exact hn
  · rw [Array.size_push] at hi
    by_cases hlt : i < nodes.size
    · rw [Array.getElem_push_lt hlt, den_prefix embed v hpre hlt, hsem i hlt]
      exact nodeVal_congr embed v (htopo i hlt) fun c hc => hagree c (by omega)
    · have : i = nodes.size := by omega
      subst this
      rw [Array.getElem_push_eq, den, getD_sweep_push_size]
      exact nodeVal_congr embed v hn hagree

omit [DecidableEq G] [Hashable G] in
/-- The read-back of a node at a position of the vector. -/
theorem den_of_get {nodes : Array (Node G)} (hinv : Inv embed v nodes) {i : Nat} {n : Node G}
    (h : nodes[i]? = some n) :
    i < nodes.size ∧ ChildrenLt n i ∧ den embed v nodes i = nodeVal embed v (sweep embed nodes v) n := by
  have hi : i < nodes.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (by omega)] at h
    cases h
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at h
  subst h
  exact ⟨hi, hinv.1 i hi, hinv.2 i hi⟩

/-- One compiler step from `s` to `s'` returning `id` with value `x`. -/
structure Step (s s' : Interner G) (id : Nat) (x : R) : Prop where
  pre : ArrayPrefix s.nodes s'.nodes
  inv : Inv embed v s'.nodes
  lt : id < s'.nodes.size
  val : den embed v s'.nodes id = x

theorem Step.refl {s : Interner G} (hinv : Inv embed v s.nodes) {id : Nat} (hid : id < s.nodes.size) :
    Step embed v s s id (den embed v s.nodes id) :=
  ⟨ArrayPrefix.refl _, hinv, hid, rfl⟩

theorem Step.trans {s₁ s₂ s₃ : Interner G} {i j : Nat} {x y : R}
    (h₁ : Step embed v s₁ s₂ i x) (h₂ : Step embed v s₂ s₃ j y) : Step embed v s₁ s₃ j y :=
  ⟨h₁.pre.trans h₂.pre, h₂.inv, h₂.lt, h₂.val⟩

theorem Step.of_eq {s s' : Interner G} {id : Nat} {x : R} {p : Interner G × Nat}
    (hp : p = (s', id)) (h : Step embed v s p.1 p.2 x) : Step embed v s s' id x := by
  subst hp; exact h

theorem Step.cast {s s' : Interner G} {id : Nat} {x y : R} (h : Step embed v s s' id x) (hxy : x = y) :
    Step embed v s s' id y := hxy ▸ h

theorem step_push {s : Interner G} (hinv : Inv embed v s.nodes) {n : Node G}
    (hn : ChildrenLt n s.nodes.size) :
    Step embed v s (s.push n).1 (s.push n).2 (nodeVal embed v (sweep embed s.nodes v) n) := by
  refine ⟨ArrayPrefix.push _ _, inv_push embed v hinv hn, ?_, ?_⟩
  · simp [Interner.push]
  · simp only [Interner.push, den]
    exact getD_sweep_push_size embed s.nodes n v

theorem step_intern {s : Interner G} (hinv : Inv embed v s.nodes) {n : Node G}
    (hn : ChildrenLt n s.nodes.size) :
    Step embed v s (s.intern n).1 (s.intern n).2 (nodeVal embed v (sweep embed s.nodes v) n) := by
  unfold Interner.intern
  split
  · split
    · rename_i id _ hget
      obtain ⟨hlt, _, hval⟩ := den_of_get embed v hinv hget
      exact ⟨ArrayPrefix.refl _, hinv, hlt, hval⟩
    · exact step_push embed v hinv hn
  · exact step_push embed v hinv hn

theorem den_of_asConst {s : Interner G} (hinv : Inv embed v s.nodes) {a : Nat} {x : G}
    (h : s.asConst a = some x) : a < s.nodes.size ∧ den embed v s.nodes a = embed x := by
  unfold Interner.asConst at h
  split at h
  · rename_i c hget
    cases h
    obtain ⟨hlt, _, hval⟩ := den_of_get embed v hinv hget
    exact ⟨hlt, by rw [hval]; rfl⟩
  · cases h

theorem step_constant {s : Interner G} (hinv : Inv embed v s.nodes) (c : G) :
    Step embed v s (s.constant c).1 (s.constant c).2 (embed c) :=
  step_intern embed v hinv (n := .const c) trivial

theorem step_add {s : Interner G} (hinv : Inv embed v s.nodes) {a b : Nat}
    (ha : a < s.nodes.size) (hb : b < s.nodes.size) :
    Step embed v s (s.add a b).1 (s.add a b).2
      (den embed v s.nodes a + den embed v s.nodes b) := by
  have hsorted : Step embed v s (s.intern (.add (min a b) (max a b))).1
      (s.intern (.add (min a b) (max a b))).2
      (den embed v s.nodes a + den embed v s.nodes b) := by
    refine (step_intern embed v hinv (n := .add (min a b) (max a b))
      ⟨by omega, by omega⟩).cast embed v ?_
    simp only [nodeVal]
    rcases Nat.le_total a b with hab | hab
    · rw [Nat.min_eq_left hab, Nat.max_eq_right hab]
    · rw [Nat.min_eq_right hab, Nat.max_eq_left hab, add_comm]
  unfold Interner.add
  split
  · rename_i x y hx hy
    rw [(den_of_asConst embed v hinv hx).2, (den_of_asConst embed v hinv hy).2, ← map_add]
    exact step_constant embed v hinv _
  · rename_i x hx _
    split
    · rename_i h0
      subst h0
      refine (Step.refl embed v hinv hb).cast embed v ?_
      rw [(den_of_asConst embed v hinv hx).2, map_zero, zero_add]
    · exact hsorted
  · rename_i y _ hy
    split
    · rename_i h0
      subst h0
      refine (Step.refl embed v hinv ha).cast embed v ?_
      rw [(den_of_asConst embed v hinv hy).2, map_zero, add_zero]
    · exact hsorted
  · exact hsorted

theorem step_neg {s : Interner G} (hinv : Inv embed v s.nodes) {a : Nat}
    (ha : a < s.nodes.size) :
    Step embed v s (s.neg a).1 (s.neg a).2 (-den embed v s.nodes a) := by
  unfold Interner.neg
  split
  · rename_i x hx
    rw [(den_of_asConst embed v hinv hx).2, ← map_neg]
    exact step_constant embed v hinv _
  · split
    · rename_i inner hget
      obtain ⟨_, hch, hval⟩ := den_of_get embed v hinv hget
      have hin : inner < s.nodes.size := by simp only [ChildrenLt] at hch; omega
      refine (Step.refl embed v hinv hin).cast embed v ?_
      rw [hval]; simp [nodeVal]
    · exact step_intern embed v hinv (n := .neg a) (show a < s.nodes.size from ha)

theorem step_sub {s : Interner G} (hinv : Inv embed v s.nodes) {a b : Nat}
    (ha : a < s.nodes.size) (hb : b < s.nodes.size) :
    Step embed v s (s.sub a b).1 (s.sub a b).2
      (den embed v s.nodes a - den embed v s.nodes b) := by
  have hplain : Step embed v s (s.intern (.sub a b)).1 (s.intern (.sub a b)).2
      (den embed v s.nodes a - den embed v s.nodes b) :=
    step_intern embed v hinv (n := .sub a b) ⟨ha, hb⟩
  unfold Interner.sub
  split
  · rename_i hab
    subst hab
    rw [sub_self, ← map_zero embed]
    exact step_constant embed v hinv _
  · split
    · rename_i x y hx hy
      rw [(den_of_asConst embed v hinv hx).2, (den_of_asConst embed v hinv hy).2, ← map_sub]
      exact step_constant embed v hinv _
    · rename_i y _ hy
      split
      · rename_i h0
        subst h0
        refine (Step.refl embed v hinv ha).cast embed v ?_
        rw [(den_of_asConst embed v hinv hy).2, map_zero, sub_zero]
      · exact hplain
    · rename_i x hx _
      split
      · rename_i h0
        subst h0
        refine (step_neg embed v hinv hb).cast embed v ?_
        rw [(den_of_asConst embed v hinv hx).2, map_zero, zero_sub]
      · exact hplain
    · exact hplain

theorem step_mul {s : Interner G} (hinv : Inv embed v s.nodes) {a b : Nat}
    (ha : a < s.nodes.size) (hb : b < s.nodes.size) :
    Step embed v s (s.mul a b).1 (s.mul a b).2
      (den embed v s.nodes a * den embed v s.nodes b) := by
  have hsorted : Step embed v s (s.intern (.mul (min a b) (max a b))).1
      (s.intern (.mul (min a b) (max a b))).2
      (den embed v s.nodes a * den embed v s.nodes b) := by
    refine (step_intern embed v hinv (n := .mul (min a b) (max a b))
      ⟨by omega, by omega⟩).cast embed v ?_
    simp only [nodeVal]
    rcases Nat.le_total a b with hab | hab
    · rw [Nat.min_eq_left hab, Nat.max_eq_right hab]
    · rw [Nat.min_eq_right hab, Nat.max_eq_left hab, mul_comm]
  unfold Interner.mul
  split
  · rename_i x y hx hy
    rw [(den_of_asConst embed v hinv hx).2, (den_of_asConst embed v hinv hy).2, ← map_mul]
    exact step_constant embed v hinv _
  · rename_i x hx _
    have hxa := (den_of_asConst embed v hinv hx).2
    split
    · rename_i h0
      subst h0
      refine (Step.refl embed v hinv ha).cast embed v ?_
      rw [hxa, map_zero, zero_mul]
    · split
      · rename_i h1
        subst h1
        refine (Step.refl embed v hinv hb).cast embed v ?_
        rw [hxa, map_one, one_mul]
      · exact hsorted
  · rename_i y _ hy
    have hyb := (den_of_asConst embed v hinv hy).2
    split
    · rename_i h0
      subst h0
      refine (Step.refl embed v hinv hb).cast embed v ?_
      rw [hyb, map_zero, mul_zero]
    · split
      · rename_i h1
        subst h1
        refine (Step.refl embed v hinv ha).cast embed v ?_
        rw [hyb, map_one, mul_one]
      · exact hsorted
  · exact hsorted

/-- The value of a lowered expression under `embed` on the row valuation `v`. -/
abbrev evalA (e : AirExpr G) : R :=
  (e.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
    (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition

/-- **Compiling an expression yields a node that sweeps to the expression's value.** -/
theorem compileExpr_sound (mw pw : Nat) (ctx : Context) :
    ∀ (e : AirExpr G) (s : Interner G) {s' : Interner G} {id : Nat},
      Inv embed v s.nodes → compileExpr mw pw ctx e s = .ok (s', id) →
      Step embed v s s' id (evalA embed v e)
  | .const c, s, s', id, hinv, h => by
    simp only [compileExpr, Except.ok.injEq] at h
    refine Step.of_eq embed v h ?_
    exact step_constant embed v hinv c
  | .main col, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .var ⟨.main, false, col⟩) trivial
    · cases h
  | .mainNext col, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .var ⟨.main, true, col⟩) trivial
    · cases h
  | .preprocessed col, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .var ⟨.preprocessed, false, col⟩) trivial
    · cases h
  | .isFirstRow, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .isFirstRow) trivial
  | .isLastRow, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .isLastRow) trivial
  | .isTransition, s, s', id, hinv, h => by
    simp only [compileExpr] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      refine Step.of_eq embed v h ?_
      exact step_intern embed v hinv (n := .isTransition) trivial
  | .add a b, s, s', id, hinv, h => by
    simp only [compileExpr, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨s1, ia⟩ := r1
      split at h
      · cases h
      · rename_i r2 h2
        obtain ⟨s2, ib⟩ := r2
        simp only [pure, Except.pure, Except.ok.injEq] at h
        have hA := compileExpr_sound mw pw ctx a s hinv h1
        have hB := compileExpr_sound mw pw ctx b s1 hA.inv h2
        have hia : den embed v s2.nodes ia = evalA embed v a := by
          rw [den_prefix embed v hB.pre hA.lt, hA.val]
        refine Step.of_eq embed v h ?_
        refine hA.trans embed v (hB.trans embed v ((step_add embed v hB.inv
          (Nat.lt_of_lt_of_le hA.lt hB.pre.size_le) hB.lt).cast embed v ?_))
        rw [hia, hB.val]; rfl
  | .sub a b, s, s', id, hinv, h => by
    simp only [compileExpr, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨s1, ia⟩ := r1
      split at h
      · cases h
      · rename_i r2 h2
        obtain ⟨s2, ib⟩ := r2
        simp only [pure, Except.pure, Except.ok.injEq] at h
        have hA := compileExpr_sound mw pw ctx a s hinv h1
        have hB := compileExpr_sound mw pw ctx b s1 hA.inv h2
        have hia : den embed v s2.nodes ia = evalA embed v a := by
          rw [den_prefix embed v hB.pre hA.lt, hA.val]
        refine Step.of_eq embed v h ?_
        refine hA.trans embed v (hB.trans embed v ((step_sub embed v hB.inv
          (Nat.lt_of_lt_of_le hA.lt hB.pre.size_le) hB.lt).cast embed v ?_))
        rw [hia, hB.val]; rfl
  | .mul a b, s, s', id, hinv, h => by
    simp only [compileExpr, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨s1, ia⟩ := r1
      split at h
      · cases h
      · rename_i r2 h2
        obtain ⟨s2, ib⟩ := r2
        simp only [pure, Except.pure, Except.ok.injEq] at h
        have hA := compileExpr_sound mw pw ctx a s hinv h1
        have hB := compileExpr_sound mw pw ctx b s1 hA.inv h2
        have hia : den embed v s2.nodes ia = evalA embed v a := by
          rw [den_prefix embed v hB.pre hA.lt, hA.val]
        refine Step.of_eq embed v h ?_
        refine hA.trans embed v (hB.trans embed v ((step_mul embed v hB.inv
          (Nat.lt_of_lt_of_le hA.lt hB.pre.size_le) hB.lt).cast embed v ?_))
        rw [hia, hB.val]; rfl
  | .neg a, s, s', id, hinv, h => by
    simp only [compileExpr, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨s1, ia⟩ := r1
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have hA := compileExpr_sound mw pw ctx a s hinv h1
      refine Step.of_eq embed v h ?_
      refine hA.trans embed v ((step_neg embed v hA.inv hA.lt).cast embed v ?_)
      rw [hA.val]; rfl

/-- **Compiling a list of expressions** returns ids that sweep to the expressions' values. -/
theorem compileExprs_sound (mw pw : Nat) (ctx : Context) :
    ∀ (es : List (AirExpr G)) (s : Interner G) {s' : Interner G} {ids : List Nat},
      Inv embed v s.nodes → compileExprs mw pw ctx es s = .ok (s', ids) →
      ArrayPrefix s.nodes s'.nodes ∧ Inv embed v s'.nodes ∧ (∀ i ∈ ids, i < s'.nodes.size) ∧
        ids.map (den embed v s'.nodes) = es.map (evalA embed v)
  | [], s, s', ids, hinv, h => by
    simp only [compileExprs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ArrayPrefix.refl _, hinv, by simp, rfl⟩
  | e :: es, s, s', ids, hinv, h => by
    simp only [compileExprs, bind, Except.bind] at h
    cases h1 : compileExpr mw pw ctx e s with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨s1, i⟩ := r1
      simp only [h1] at h
      cases h2 : compileExprs mw pw ctx es s1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨s2, is⟩ := r2
        simp only [h2] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hE := compileExpr_sound embed v mw pw ctx e s hinv h1
        obtain ⟨hpre, hinv2, hlt, hvals⟩ := compileExprs_sound mw pw ctx es s1 hE.inv h2
        refine ⟨hE.pre.trans hpre, hinv2, ?_, ?_⟩
        · intro j hj
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact Nat.lt_of_lt_of_le hE.lt hpre.size_le
          · exact hlt j hj
        · simp only [List.map_cons, hvals, List.cons.injEq, and_true]
          rw [den_prefix embed v hpre hE.lt, hE.val]

/-- The swept values of a lookup's ids. -/
abbrev denPair (nodes : Array (Node G)) (p : Nat × List Nat) : R × List R :=
  (den embed v nodes p.1, p.2.map (den embed v nodes))

/-- The values of a lowered lookup. -/
abbrev evalLookup (l : AirLookup G) : R × List R :=
  (evalA embed v l.multiplicity, l.args.map (evalA embed v))

omit [DecidableEq G] [Hashable G] in
theorem denPair_prefix {a b : Array (Node G)} (h : ArrayPrefix a b) {p : Nat × List Nat}
    (hp : p.1 < a.size ∧ ∀ x ∈ p.2, x < a.size) :
    denPair embed v b p = denPair embed v a p := by
  simp only [denPair, den_prefix embed v h hp.1, Prod.mk.injEq, true_and]
  exact List.map_congr_left fun x hx => den_prefix embed v h (hp.2 x hx)

/-- **Compiling lookups** returns, in order, ids that sweep to the lookups' values. -/
theorem compileLookups_sound (mw pw : Nat) :
    ∀ (ls : List (AirLookup G)) (s : Interner G) {s' : Interner G} {ids : List (Nat × List Nat)},
      Inv embed v s.nodes → compileLookups mw pw ls s = .ok (s', ids) →
      ArrayPrefix s.nodes s'.nodes ∧ Inv embed v s'.nodes ∧
        (∀ p ∈ ids, p.1 < s'.nodes.size ∧ ∀ x ∈ p.2, x < s'.nodes.size) ∧
        ids.map (denPair embed v s'.nodes) = ls.map (evalLookup embed v)
  | [], s, s', ids, hinv, h => by
    simp only [compileLookups, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ArrayPrefix.refl _, hinv, by simp, rfl⟩
  | l :: ls, s, s', ids, hinv, h => by
    simp only [compileLookups, bind, Except.bind] at h
    cases h1 : compileExpr mw pw .lookup l.multiplicity s with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨s1, m⟩ := r1
      simp only [h1] at h
      cases h2 : compileExprs mw pw .lookup l.args s1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨s2, as⟩ := r2
        simp only [h2] at h
        cases h3 : compileLookups mw pw ls s2 with
        | error _ => rw [h3] at h; cases h
        | ok r3 =>
          obtain ⟨s3, rest⟩ := r3
          simp only [h3] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hM := compileExpr_sound embed v mw pw .lookup l.multiplicity s hinv h1
          obtain ⟨hpre2, hinv2, hlt2, hvals2⟩ :=
            compileExprs_sound embed v mw pw .lookup l.args s1 hM.inv h2
          obtain ⟨hpre3, hinv3, hlt3, hvals3⟩ := compileLookups_sound mw pw ls s2 hinv2 h3
          have hbound : m < s2.nodes.size ∧ ∀ x ∈ as, x < s2.nodes.size :=
            ⟨Nat.lt_of_lt_of_le hM.lt hpre2.size_le, hlt2⟩
          refine ⟨(hM.pre.trans hpre2).trans hpre3, hinv3, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨Nat.lt_of_lt_of_le hbound.1 hpre3.size_le,
                fun x hx => Nat.lt_of_lt_of_le (hbound.2 x hx) hpre3.size_le⟩
            · exact hlt3 p hp
          · simp only [List.map_cons, hvals3, List.cons.injEq, and_true]
            rw [denPair_prefix embed v hpre3 hbound]
            simp only [denPair, evalLookup, hvals2, Prod.mk.injEq, and_true]
            rw [den_prefix embed v hpre2 hM.lt, hM.val]

/-- **Compiling constraints**: all recorded roots vanish iff all constraints vanish. -/
theorem compileZeros_sound (mw pw : Nat) :
    ∀ (es : List (AirExpr G)) (s : Interner G) {s' : Interner G} {roots : List Nat},
      Inv embed v s.nodes → compileZeros mw pw es s = .ok (s', roots) →
      ArrayPrefix s.nodes s'.nodes ∧ Inv embed v s'.nodes ∧ (∀ r ∈ roots, r < s'.nodes.size) ∧
        ((∀ r ∈ roots, den embed v s'.nodes r = 0) ↔ ∀ e ∈ es, evalA embed v e = 0)
  | [], s, s', roots, hinv, h => by
    simp only [compileZeros, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ArrayPrefix.refl _, hinv, by simp, by simp⟩
  | e :: es, s, s', roots, hinv, h => by
    simp only [compileZeros, bind, Except.bind] at h
    cases h1 : compileExpr mw pw .base e s with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨s1, r⟩ := r1
      simp only [h1] at h
      cases h2 : rootOf s1 r with
      | error _ => rw [h2] at h; cases h
      | ok root =>
        simp only [h2] at h
        cases h3 : compileZeros mw pw es s1 with
        | error _ => rw [h3] at h; cases h
        | ok r3 =>
          obtain ⟨s3, rest⟩ := r3
          simp only [h3] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hE := compileExpr_sound embed v mw pw .base e s hinv h1
          obtain ⟨hpre3, hinv3, hlt3, hiff3⟩ := compileZeros_sound mw pw es s1 hE.inv h3
          have hrootSpec : (root = some r) ∨ (root = none ∧ evalA embed v e = 0) := by
            unfold rootOf at h2
            split at h2
            · rename_i c hc
              split at h2
              · rename_i h0
                subst h0
                simp only [Except.ok.injEq] at h2
                refine Or.inr ⟨h2.symm, ?_⟩
                rw [← hE.val, (den_of_asConst embed v hE.inv hc).2, map_zero]
              · cases h2
            · simp only [Except.ok.injEq] at h2
              exact Or.inl h2.symm
          refine ⟨hE.pre.trans hpre3, hinv3, ?_, ?_⟩
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · rcases hrootSpec with rfl | ⟨rfl, _⟩
              · simp only [Option.toList_some, List.mem_singleton] at hx
                subst hx
                exact Nat.lt_of_lt_of_le hE.lt hpre3.size_le
              · simp at hx
            · exact hlt3 x hx
          · have hr : r < s1.nodes.size := hE.lt
            simp only [List.mem_append, List.mem_cons, forall_eq_or_imp]
            rw [← hiff3]
            rcases hrootSpec with rfl | ⟨rfl, he⟩
            · simp only [Option.toList_some, List.mem_singleton]
              have hval : den embed v s3.nodes r = evalA embed v e := by
                rw [den_prefix embed v hpre3 hr, hE.val]
              constructor
              · intro hall
                exact ⟨by rw [← hval]; exact hall r (Or.inl rfl), fun x hx => hall x (Or.inr hx)⟩
              · rintro ⟨h0, hrest⟩ x (rfl | hx)
                · rw [hval]; exact h0
                · exact hrest x hx
            · simp only [Option.toList_none, List.not_mem_nil, false_or, he, true_and]

theorem mem_dedupAdjacent {x : Nat} : ∀ {l : List Nat}, x ∈ dedupAdjacent l ↔ x ∈ l
  | [] => by simp [dedupAdjacent]
  | [a] => by simp [dedupAdjacent]
  | a :: b :: rest => by
    have ih := @mem_dedupAdjacent x (b :: rest)
    unfold dedupAdjacent
    split
    · rename_i hab
      subst hab
      rw [ih]
      simp
    · simp only [List.mem_cons] at ih ⊢
      rw [ih]

theorem mem_canonicalZeros {x : Nat} {zs : List Nat} : x ∈ canonicalZeros zs ↔ x ∈ zs := by
  unfold canonicalZeros
  rw [mem_dedupAdjacent]
  exact (List.mergeSort_perm zs _).mem_iff

section ExprOps

variable (mr nr pr : Nat → R) (iF iL iT : R)

omit [DecidableEq G] [Hashable G] in
theorem eval_map_negOp (a : AirExpr G) :
    (a.negOp.map embed).eval mr nr pr iF iL iT = -(a.map embed).eval mr nr pr iF iL iT := by
  cases a <;> simp [AirExpr.negOp, AirExpr.map, AirExpr.eval]

omit [Hashable G] in
theorem eval_map_addOp (a b : AirExpr G) :
    ((a.addOp b).map embed).eval mr nr pr iF iL iT =
      (a.map embed).eval mr nr pr iF iL iT + (b.map embed).eval mr nr pr iF iL iT := by
  unfold AirExpr.addOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval]

omit [Hashable G] in
theorem eval_map_subOp (a b : AirExpr G) :
    ((a.subOp b).map embed).eval mr nr pr iF iL iT =
      (a.map embed).eval mr nr pr iF iL iT - (b.map embed).eval mr nr pr iF iL iT := by
  unfold AirExpr.subOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval, eval_map_negOp]

omit [Hashable G] in
theorem eval_map_mulOp (a b : AirExpr G) :
    ((a.mulOp b).map embed).eval mr nr pr iF iL iT =
      (a.map embed).eval mr nr pr iF iL iT * (b.map embed).eval mr nr pr iF iL iT := by
  unfold AirExpr.mulOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval]

omit [Hashable G] in
/-- Building an expression with multi-stark's operators commutes with mapping its constants along
a ring homomorphism, under any valuation of the target ring. -/
theorem eval_map_ofOps (e : AirExpr G) :
    (e.ofOps.map embed).eval mr nr pr iF iL iT = (e.map embed).eval mr nr pr iF iL iT := by
  induction e with
  | add a b iha ihb => simp only [AirExpr.ofOps, eval_map_addOp, AirExpr.map, AirExpr.eval, iha, ihb]
  | sub a b iha ihb => simp only [AirExpr.ofOps, eval_map_subOp, AirExpr.map, AirExpr.eval, iha, ihb]
  | mul a b iha ihb => simp only [AirExpr.ofOps, eval_map_mulOp, AirExpr.map, AirExpr.eval, iha, ihb]
  | neg a iha => simp only [AirExpr.ofOps, eval_map_negOp, AirExpr.map, AirExpr.eval, iha]
  | _ => rfl

end ExprOps

omit [Hashable G] in
theorem evalA_ofOps (e : AirExpr G) : evalA embed v e.ofOps = evalA embed v e :=
  eval_map_ofOps embed _ _ _ _ _ _ e

omit [Hashable G] in
theorem evalLookup_ofOps (l : AirLookup G) : evalLookup embed v l.ofOps = evalLookup embed v l := by
  simp only [evalLookup, AirLookup.ofOps, evalA_ofOps, List.map_map, Function.comp_def]

/-- **The graph compiler on a circuit input**: the input lookups sweep, in order, to their
values, and all canonical roots vanish iff all input constraints vanish. -/
theorem compileGraph_sound {inp : CircuitInput G} {g : RawGraph G}
    (h : compileGraph inp = .ok g) :
    Inv embed v g.interner.nodes ∧
      (∀ p ∈ g.lookups, p.1 < g.interner.nodes.size ∧ ∀ x ∈ p.2, x < g.interner.nodes.size) ∧
      g.lookups.map (denPair embed v g.interner.nodes) = inp.lookups.map (evalLookup embed v) ∧
      (∀ z ∈ g.zeros, z < g.interner.nodes.size) ∧
      ((∀ z ∈ g.zeros, den embed v g.interner.nodes z = 0) ↔
        ∀ e ∈ inp.constraints, evalA embed v e = 0) := by
  simp only [compileGraph, bind, Except.bind] at h
  cases h1 : compileLookups inp.mainWidth inp.preprocessed.width (inp.lookups.map AirLookup.ofOps)
      Interner.empty with
  | error _ => rw [h1] at h; cases h
  | ok r1 =>
    obtain ⟨s1, lks⟩ := r1
    simp only [h1] at h
    cases h2 : compileZeros inp.mainWidth inp.preprocessed.width
        (inp.constraints.map AirExpr.ofOps) s1 with
    | error _ => rw [h2] at h; cases h
    | ok r2 =>
      obtain ⟨s2, roots⟩ := r2
      simp only [h2] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨_, hinv1, hlt1, hvals1⟩ :=
        compileLookups_sound embed v inp.mainWidth inp.preprocessed.width _
          Interner.empty (inv_empty embed v) h1
      obtain ⟨hpre2, hinv2, hlt2, hiff2⟩ :=
        compileZeros_sound embed v inp.mainWidth inp.preprocessed.width _ s1 hinv1 h2
      refine ⟨hinv2, ?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨hm, has⟩ := hlt1 p hp
        exact ⟨Nat.lt_of_lt_of_le hm hpre2.size_le,
          fun x hx => Nat.lt_of_lt_of_le (has x hx) hpre2.size_le⟩
      · have hofOps : (inp.lookups.map AirLookup.ofOps).map (evalLookup embed v) =
            inp.lookups.map (evalLookup embed v) := by
          rw [List.map_map]
          exact List.map_congr_left fun l _ => evalLookup_ofOps embed v l
        rw [← hofOps, ← hvals1]
        exact List.map_congr_left fun p hp => denPair_prefix embed v hpre2 (hlt1 p hp)
      · intro z hz
        exact hlt2 z (mem_canonicalZeros.mp hz)
      · have hofOps : (∀ e ∈ inp.constraints.map AirExpr.ofOps, evalA embed v e = 0) ↔
            ∀ e ∈ inp.constraints, evalA embed v e = 0 := by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            evalA_ofOps]
        rw [← hofOps, ← hiff2]
        exact forall_congr' fun z => by rw [mem_canonicalZeros]

end Sem

section Lowering

variable {G : Type} [CommRing G] [DecidableEq G] [Hashable G]
variable {R : Type} [CommRing R] (embed : G →+* R) (v : RowValues R)

omit [Hashable G] in
/-- Constant folding commutes with mapping constants along a ring homomorphism, under any
valuation of the target ring. -/
theorem eval_map_fold (mr nr pr : Nat → R) (iF iL iT : R) (e : AirExpr G) :
    (e.fold.map embed).eval mr nr pr iF iL iT = (e.map embed).eval mr nr pr iF iL iT := by
  induction e with
  | const _ | main _ | mainNext _ | preprocessed _ | isFirstRow | isLastRow | isTransition => rfl
  | add a b iha ihb =>
      simp only [AirExpr.fold, AirExpr.map, AirExpr.eval]
      rw [← iha, ← ihb]
      generalize a.fold = a'
      generalize b.fold = b'
      cases a' <;> cases b' <;> simp only [AirExpr.map, AirExpr.eval] <;>
        (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval, map_add, map_zero]
  | sub a b iha ihb =>
      simp only [AirExpr.fold, AirExpr.map, AirExpr.eval]
      rw [← iha, ← ihb]
      generalize a.fold = a'
      generalize b.fold = b'
      split_ifs with heq
      · simp [AirExpr.map, AirExpr.eval, heq]
      · cases a' <;> cases b' <;> simp only [AirExpr.map, AirExpr.eval] <;>
          (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval, map_sub, map_zero]
  | mul a b iha ihb =>
      simp only [AirExpr.fold, AirExpr.map, AirExpr.eval]
      rw [← iha, ← ihb]
      generalize a.fold = a'
      generalize b.fold = b'
      cases a' <;> cases b' <;> simp only [AirExpr.map, AirExpr.eval] <;>
        (try split_ifs) <;> simp_all [AirExpr.map, AirExpr.eval, map_mul, map_zero, map_one]
  | neg a iha =>
      simp only [AirExpr.fold, AirExpr.map, AirExpr.eval]
      rw [← iha]
      generalize a.fold = a'
      cases a' <;> simp [AirExpr.map, AirExpr.eval, map_neg]

omit [Hashable G] in
theorem evalA_fold (e : AirExpr G) : evalA embed v e.fold = evalA embed v e :=
  eval_map_fold embed _ _ _ _ _ _ e

omit [Hashable G] in
/-- An expression that the derived `!=` does not tell apart from the constant `0` is the
constant `0`. -/
theorem eq_const_zero_of_bne_false {f : AirExpr G}
    (h : (f != AirExpr.const 0) = false) : f = .const 0 := by
  cases f
  case const c =>
    have h' : (AirExpr.const c == AirExpr.const (0 : G)) = true := by simpa [bne] using h
    have hc : (c == 0) = true := h'
    rw [beq_iff_eq.mp hc]
  all_goals cases h

omit [Hashable G] in
/-- The constraints of a compiled circuit (folded, without the constant `0`, deduplicated) all
vanish iff those of its input do. -/
theorem compileCircuit_constraints_iff (inp : CircuitInput G) (ext : Nat) :
    (∀ e ∈ (compileCircuit inp ext).constraints, evalA embed v e = 0) ↔
      ∀ e ∈ inp.constraints, evalA embed v e = 0 := by
  simp only [compileCircuit, List.mem_dedup, List.mem_filter, List.mem_map]
  constructor
  · intro hall e he
    cases h0 : (e.fold != AirExpr.const 0)
    · rw [← evalA_fold embed v, eq_const_zero_of_bne_false h0]
      simp only [evalA, AirExpr.map, AirExpr.eval, map_zero]
    · rw [← evalA_fold embed v]
      exact hall _ ⟨⟨e, he, rfl⟩, h0⟩
  · rintro hall _ ⟨⟨e, he, rfl⟩, _⟩
    rw [evalA_fold embed v]
    exact hall e he

omit [Hashable G] in
theorem lowerInput_constraints_iff (logBlowup ext : Nat) (inp : CircuitInput G) :
    (∀ e ∈ (lowerInput logBlowup ext inp).constraints, evalA embed v e = 0) ↔
      ∀ e ∈ inp.constraints, evalA embed v e = 0 := by
  unfold lowerInput
  rw [(retune_lookups_perm (compileCircuit inp ext) (2 ^ logBlowup) ext).2.2.2]
  exact compileCircuit_constraints_iff embed v inp ext

omit [CommRing G] [DecidableEq G] [Hashable G] in
theorem nodeVal_mapNode {F : Type} (f : G → F) (ι : F → R) (buf : Array R) (n : Node G) :
    nodeVal ι v buf (mapNode f n) = nodeVal (ι ∘ f) v buf n := by
  cases n <;> rfl

omit [CommRing G] [DecidableEq G] [Hashable G] in
/-- Sweeping a graph with mapped constants is sweeping the original graph with the composed
reading of constants. -/
theorem sweep_map_mapNode {F : Type} (f : G → F) (ι : F → R) (nodes : Array (Node G)) :
    sweep ι (nodes.map (mapNode f)) v = sweep (ι ∘ f) nodes v := by
  unfold sweep
  rw [Array.foldl_map]
  simp only [nodeVal_mapNode]

omit [CommRing G] [Hashable G] in
theorem matchLookup_mem {inputs : List (AirLookup G)} {ids : List (Nat × List Nat)}
    {l : AirLookup G} {id : Nat × List Nat} (h : matchLookup inputs ids l = .ok id) :
    (l, id) ∈ inputs.zip ids := by
  unfold matchLookup at h
  split at h
  · rename_i p hp
    simp only [Except.ok.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hp
    have hpred := List.find?_some hp
    simp only [decide_eq_true_eq] at hpred
    subst hpred
    exact hmem
  · cases h

theorem zip_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map f = ys.map g → ∀ p ∈ ys.zip xs, f p.2 = g p.1
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | x :: xs, y :: ys, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zip_of_map_eq h.2 p hp

theorem mapM_except_forall₂ {α β : Type} (f : α → Except String β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact List.Forall₂.nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : f x with
    | error _ => rw [hx] at h; cases h
    | ok y =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | error _ => rw [hxs] at h; cases h
      | ok ys' =>
        simp only [hxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact List.Forall₂.cons hx (mapM_except_forall₂ f hxs)

end Lowering

end Ix.Cert.MultiStark.KeyGraph

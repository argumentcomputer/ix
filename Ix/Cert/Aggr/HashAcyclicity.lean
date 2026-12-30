import Ix.Aggr.Verification
import Ix.Cert.Aggr.Shapes

/-! # Derived Tree-Order Acyclicity & Positional Discharge (`Ix.Cert.Aggr.HashAcyclicity`)

Derives aggregation DAG acyclicity **purely from the positional left-to-right discharge discipline**
enforced by `Aggr.JoinRel` (flat joins Shapes `2–5`) and `Aggr.StructuralJoinRel` (structural
Merkle joins Shapes `6–9`), together with closed cross-binding joins (Shape `15`) and catalog
unions (Shape `16`) — with **zero** global `WellFounded sem.Dep`, **zero** leaf-local
well-foundedness hypotheses (`hLeafWf` / `hBatchWf`), and **zero** hash-oracle log assumptions.

## Main results

1. **Positional tree-order invariant (`OrderedLeaf`, `TreeOrderDischarged`):**
   Every leaf `k` in the in-order traversal `leaves` of a `.checkEnv` aggregation tree has all of
   its discharged assumptions satisfied by strictly earlier leaves `j < k`:
   `∀ k < leaves.length, ∀ a, leaves[k].A a → Aroot a ∨ ∃ j < k, leaves[j].S a`.
   - `treeOrderDischarged_join` / `treeOrderDischarged_structuralJoin` / `treeOrderDischarged_closedUnion`:
     compositional closure across flat joins, structural joins, and closed cross-binding joins.
   - `treeOrderDischarged_antiCycle` & `treeOrderDischarged_twoShard_cycle_impossible`:
     arbitrary-depth anti-cycle impossibility — no mutual cycle (such as `A = ({X}, {Y})`,
     `B = ({Y}, {X})`) can ever produce an unconditional root `Aroot = ∅` under any tree topology
     of any depth.
   - `treeOrderDischarged_firstOwner`: canonical minimal-index owner witness showing duplicate
     subject ownership across Shapes `6–9` is harmless and deduplicates cleanly.
2. **Derived induction & stateful environment gluing (`Nat` induction, zero `WellFounded`):**
   - `treeOrderDischarged_conditional_sound` & `treeOrderDischarged_unconditional_sound`:
     composes per-leaf conditional validity across any tree in positional order.
   - `treeOrderDischarged_stateful_glue`: stateful environment-extension fold supporting both
     open root assumptions (`Aroot ≠ ∅`) and idempotent duplicate ownership in Shapes `6–9`.
   - `dagClosed_list_of_treeOrderDischarged`: derives positional `dag_closed` directly from
     `TreeOrderDischarged` when `Aroot = ∅`.
3. **19-shape tree-order extraction & soundness (including Shape 15 & Shape 16 `Catalog`):**
   - `AcceptedAggrTree.inOrderCheckEnvLeaves` & `acceptedAggrTree_checkEnv_treeOrder`: computable
     in-order leaf extraction for `AcceptedAggrTree`.
   - `aggrDerivation19_checkEnv_treeOrder` & `aggrDerivation19_catalog_treeOrder`: positional
     tree-order extraction across all 19 shapes including Shape `16` `Catalog` (closing the prior
     `| catalogJoin => trivial` gap).
   - `aggrDerivation19_checkEnv_conditional_sound_treeOrder`,
     `aggrDerivation19_checkEnv_unconditional_sound_treeOrder`, and
     `aggrDerivation19_catalog_sound_treeOrder`: end-to-end soundness across all 11 validator
     modes and catalogs with **zero** `WellFounded` hypothesis.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.HashAcyclicity

open _root_.Aggr
open Ix.Cert.Aggr
open Ix.Cert.MultiStark (K)
open Ix.DynamicLink (EvalAssumption DynamicLinkStatement LinkedCircuitEntry)

/-! ## Section 1: Positional Tree-Order Invariant & Anti-Cycle Impossibility -/

/-- A single leaf's `(subjects, assumptions)` pair in the in-order traversal of an aggregation
tree. -/
structure OrderedLeaf (α : Type) where
  S : α → Prop
  A : α → Prop

/-- **Positional left-to-right discharge invariant (`TreeOrderDischarged`).**
An ordered list `leaves` of base `(S, A)` shards accounts for `(Sroot, Aroot)` iff:
1. `subjects_iff`: `Sroot` is the exact union of all leaves' subject sets; and
2. `discharged`: every assumption `a` of leaf `k` is either still open in `Aroot` or already
   proved as a subject of some strictly earlier leaf `j < k`.

Because `j < k` is strict on `Nat`, cross-shard dependency order is inherently acyclic with zero
`WellFounded` assumption. -/
structure TreeOrderDischarged {α : Type} (leaves : List (OrderedLeaf α))
    (Sroot Aroot : α → Prop) : Prop where
  subjects_iff : ∀ x, Sroot x ↔ ∃ (k : Nat) (hk : k < leaves.length), leaves[k].S x
  discharged : ∀ (k : Nat) (hk : k < leaves.length) (a : α),
    leaves[k].A a → Aroot a ∨ ∃ (j : Nat) (hj : j < k), (leaves[j]'(Nat.lt_trans hj hk)).S a

/-- A single leaf `(S, A)` trivially satisfies `TreeOrderDischarged [⟨S, A⟩] S A`. -/
theorem treeOrderDischarged_singleton {α : Type} (S A : α → Prop) :
    TreeOrderDischarged [⟨S, A⟩] S A where
  subjects_iff x := by
    constructor
    · intro hx
      exact ⟨0, Nat.zero_lt_one, hx⟩
    · rintro ⟨k, hk, hxk⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact hxk
  discharged k hk a ha := by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact Or.inl ha

/-- **Binary unidirectional join preserves `TreeOrderDischarged` (Shapes `2–5`).**
Concatenating `leavesL ++ leavesR` under any `JoinRel SL AL SR AR Sout Aout` discharges every
removed right assumption against some strictly earlier leaf in `leavesL` (`j < leavesL.length ≤ k`)
while preserving every left assumption in `Aout`. -/
theorem treeOrderDischarged_join {α : Type}
    {leavesL leavesR : List (OrderedLeaf α)} {SL AL SR AR Sout Aout : α → Prop}
    (hL : TreeOrderDischarged leavesL SL AL)
    (hR : TreeOrderDischarged leavesR SR AR)
    (hJoin : JoinRel SL AL SR AR Sout Aout) :
    TreeOrderDischarged (leavesL ++ leavesR) Sout Aout where
  subjects_iff x := by
    rw [hJoin.subjects_iff, hL.subjects_iff, hR.subjects_iff]
    constructor
    · rintro (⟨k, hk, hxk⟩ | ⟨k, hk, hxk⟩)
      · refine ⟨k, by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_left hk]
        exact hxk
      · refine ⟨leavesL.length + k, by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa only [Nat.add_sub_cancel_left] using hxk
    · rintro ⟨k, hk, hxk⟩
      by_cases hlt : k < leavesL.length
      · rw [List.getElem_append_left hlt] at hxk
        exact Or.inl ⟨k, hlt, hxk⟩
      · have hle : leavesL.length ≤ k := Nat.le_of_not_lt hlt
        have hk' : k - leavesL.length < leavesR.length := by
          rw [List.length_append] at hk; omega
        rw [List.getElem_append_right hle] at hxk
        exact Or.inr ⟨k - leavesL.length, hk', hxk⟩
  discharged k hk a ha := by
    by_cases hlt : k < leavesL.length
    · rw [List.getElem_append_left hlt] at ha
      rcases hL.discharged k hlt a ha with hAL | ⟨j, hj, hSj⟩
      · exact Or.inl (hJoin.left_preserved a hAL)
      · refine Or.inr ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hSj
    · have hle : leavesL.length ≤ k := Nat.le_of_not_lt hlt
      have hk' : k - leavesL.length < leavesR.length := by
        rw [List.length_append] at hk; omega
      rw [List.getElem_append_right hle] at ha
      rcases hR.discharged (k - leavesL.length) hk' a ha with hAR | ⟨j', hj', hSj'⟩
      · by_cases hAout : Aout a
        · exact Or.inl hAout
        · have hSL : SL a := hJoin.discharge_right a hAR hAout
          obtain ⟨j, hjL, hSj⟩ := (hL.subjects_iff a).mp hSL
          refine Or.inr ⟨j, Nat.lt_of_lt_of_le hjL hle, ?_⟩
          rw [List.getElem_append_left hjL]
          exact hSj
      · refine Or.inr ⟨leavesL.length + j', by omega, ?_⟩
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa only [Nat.add_sub_cancel_left] using hSj'

/-- **Structural Merkle join preserves `TreeOrderDischarged` (Shapes `6–9`).** -/
theorem treeOrderDischarged_structuralJoin {α : Type}
    {leavesL leavesR : List (OrderedLeaf α)} {SL AL SR AR Sout Aout : α → Prop}
    (hL : TreeOrderDischarged leavesL SL AL)
    (hR : TreeOrderDischarged leavesR SR AR)
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout) :
    TreeOrderDischarged (leavesL ++ leavesR) Sout Aout :=
  treeOrderDischarged_join hL hR hJoin.toJoinRel

/-- **Closed union preserves `TreeOrderDischarged` (Shape `15` cross-binding).** -/
theorem treeOrderDischarged_closedUnion {α : Type}
    {leavesL leavesR : List (OrderedLeaf α)} {SL SR Sout : α → Prop}
    (hL : TreeOrderDischarged leavesL SL (fun _ => False))
    (hR : TreeOrderDischarged leavesR SR (fun _ => False))
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x) :
    TreeOrderDischarged (leavesL ++ leavesR) Sout (fun _ => False) :=
  treeOrderDischarged_join hL hR
    { subjects_iff := hSubj
      left_preserved := fun _ h => h
      discharge_right := fun _ h _ => False.elim h
      assumptions_sub := fun _ h => False.elim h }

/-- Every assumption of the leftmost leaf `leaves[0]` must remain open in `Aroot` (since no
strictly earlier leaf `j < 0` exists). -/
theorem treeOrderDischarged_first_asm_in_root {α : Type}
    {leaves : List (OrderedLeaf α)} {Sroot Aroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot Aroot) (hne : 0 < leaves.length)
    {a : α} (ha : leaves[0].A a) : Aroot a := by
  rcases h.discharged 0 hne a ha with hA | ⟨j, hj, _⟩
  · exact hA
  · exact absurd hj (Nat.not_lt_zero j)

/-- **Arbitrary-depth anti-cycle impossibility theorem.**
Whenever every base leaf in a non-empty tree carries at least one assumption (as in ANY mutual
dependency cycle of any length `m ≥ 1`), the tree can NEVER close to an unconditional root
`∀ a, ¬ Aroot a`, regardless of tree depth, duplication, or flat/structural join ordering. -/
theorem treeOrderDischarged_antiCycle {α : Type}
    {leaves : List (OrderedLeaf α)} {Sroot Aroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot Aroot)
    (hne : leaves ≠ [])
    (hAllNeed : ∀ leaf ∈ leaves, ∃ a, leaf.A a) :
    ∃ a, Aroot a := by
  have hpos : 0 < leaves.length := List.length_pos_of_ne_nil hne
  obtain ⟨a, ha⟩ := hAllNeed leaves[0] (List.getElem_mem hpos)
  exact ⟨a, treeOrderDischarged_first_asm_in_root h hpos ha⟩

/-- **Concrete 2-shard mutual-cycle impossibility (`A = ({X}, {Y})`, `B = ({Y}, {X})`).**
No non-empty aggregation tree built from a cyclic pair `A = ({X}, {Y})` and `B = ({Y}, {X})`
(in either order, with arbitrary nesting or duplication, via flat or structural joins) can yield
an unconditional root `Aroot = fun _ => False`. -/
theorem treeOrderDischarged_twoShard_cycle_impossible {α : Type} (x y : α)
    {leaves : List (OrderedLeaf α)} {Sroot : α → Prop}
    (hne : leaves ≠ [])
    (hCycle : ∀ leaf ∈ leaves,
      (leaf.S = (fun z => z = x) ∧ leaf.A = (fun z => z = y)) ∨
      (leaf.S = (fun z => z = y) ∧ leaf.A = (fun z => z = x))) :
    ¬ TreeOrderDischarged leaves Sroot (fun _ => False) := by
  intro h
  obtain ⟨_, hFalse⟩ := treeOrderDischarged_antiCycle h hne fun leaf hmem => by
    rcases hCycle leaf hmem with ⟨_, hA⟩ | ⟨_, hA⟩
    · exact ⟨y, hA ▸ rfl⟩
    · exact ⟨x, hA ▸ rfl⟩
  exact hFalse

/-- **Canonical first-owner deduplication (Shapes `6–9` duplicate ownership).**
Every subject `x ∈ Sroot` has a unique minimal index `k < leaves.length` such that `leaves[k].S x`
and no strictly earlier leaf `j < k` claims `x`. -/
theorem treeOrderDischarged_firstOwner {α : Type}
    {leaves : List (OrderedLeaf α)} {Sroot Aroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot Aroot) {x : α} (hx : Sroot x) :
    ∃ (k : Nat) (hk : k < leaves.length),
      leaves[k].S x ∧ ∀ (j : Nat) (hj : j < k), ¬ (leaves[j]'(Nat.lt_trans hj hk)).S x := by
  classical
  have hex : ∃ k : Nat, ∃ hk : k < leaves.length, leaves[k].S x := (h.subjects_iff x).mp hx
  let k := Nat.find hex
  obtain ⟨hk, hSk⟩ := Nat.find_spec hex
  refine ⟨k, hk, hSk, fun j hj hSj => Nat.find_min hex hj ⟨Nat.lt_trans hj hk, hSj⟩⟩

/-! ## Section 2: Positional Induction & Stateful Environment Gluing (Zero `WellFounded`) -/

/-- **Conditional tree-order soundness by `Nat` induction (zero `WellFounded`).**
Given `TreeOrderDischarged leaves Sroot Aroot`, if every root assumption satisfies `Valid`
(`hRootAsms`) and each leaf `k` preserves `Valid` from its assumptions to its subjects
(`hLeafStep`), then EVERY root subject `x ∈ Sroot` satisfies `Valid x`. -/
theorem treeOrderDischarged_conditional_sound {α : Type}
    {leaves : List (OrderedLeaf α)} {Sroot Aroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot Aroot)
    {Valid : α → Prop}
    (hRootAsms : ∀ a, Aroot a → Valid a)
    (hLeafStep : ∀ (k : Nat) (hk : k < leaves.length),
      (∀ a, leaves[k].A a → Valid a) → ∀ s, leaves[k].S s → Valid s) :
    ∀ x, Sroot x → Valid x := by
  have hPrefix : ∀ (n : Nat) (hn : n ≤ leaves.length),
      ∀ (j : Nat) (hj : j < n), ∀ s, (leaves[j]'(Nat.lt_of_lt_of_le hj hn)).S s →
        Valid s := by
    intro n
    induction n with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro hle j hj s hs
      have hm : m < leaves.length := Nat.lt_of_succ_le hle
      by_cases hjm : j < m
      · exact ih (Nat.le_of_lt hm) j hjm s hs
      · have hjeq : j = m := by omega
        subst hjeq
        refine hLeafStep j hm (fun a ha => ?_) s hs
        rcases h.discharged j hm a ha with hAroot | ⟨i, hi, hSi⟩
        · exact hRootAsms a hAroot
        · exact ih (Nat.le_of_lt hm) i hi a hSi
  intro x hx
  obtain ⟨k, hk, hSk⟩ := (h.subjects_iff x).mp hx
  exact hPrefix leaves.length (Nat.le_refl _) k hk x hSk

/-- **Unconditional tree-order soundness (`Aroot = ∅`, zero `WellFounded`).** -/
theorem treeOrderDischarged_unconditional_sound {α : Type}
    {leaves : List (OrderedLeaf α)} {Sroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot (fun _ => False))
    {Valid : α → Prop}
    (hLeafStep : ∀ (k : Nat) (hk : k < leaves.length),
      (∀ a, leaves[k].A a → Valid a) → ∀ s, leaves[k].S s → Valid s) :
    ∀ x, Sroot x → Valid x :=
  treeOrderDischarged_conditional_sound h (fun _ hF => False.elim hF) hLeafStep

/-- **Conditional & idempotent stateful environment gluing (Shapes `2–9`, `15`, `16`).**
Starting from any base environment `env₀` satisfying `Inv env₀` and covering every open root
assumption `a ∈ Aroot`, folds leaf-by-leaf in positional tree order into a single final
environment `envFin` extending `env₀`, satisfying `Inv envFin`, and storing every root subject
`x ∈ Sroot`. Duplicate ownership across leaves (permitted by Shapes `6–9`) is completely harmless
because storage is monotone (`Stored env y → Stored env' y`) and idempotent. -/
theorem treeOrderDischarged_stateful_glue {α Env : Type}
    {leaves : List (OrderedLeaf α)} {Sroot Aroot : α → Prop}
    (h : TreeOrderDischarged leaves Sroot Aroot)
    {Inv : Env → Prop} {Stored : Env → α → Prop}
    (env₀ : Env) (hInv₀ : Inv env₀) (hRootAsms : ∀ a, Aroot a → Stored env₀ a)
    (hStep : ∀ (k : Nat) (hk : k < leaves.length) (env : Env),
      Inv env →
      (∀ a, leaves[k].A a → Stored env a) →
      ∃ env', Inv env' ∧
        (∀ y, Stored env y → Stored env' y) ∧
        (∀ s, leaves[k].S s → Stored env' s)) :
    ∃ envFin : Env, Inv envFin ∧
      (∀ y, Stored env₀ y → Stored envFin y) ∧
      (∀ x, Sroot x → Stored envFin x) := by
  have hPrefix : ∀ (n : Nat) (hn : n ≤ leaves.length),
      ∃ env : Env, Inv env ∧
        (∀ y, Stored env₀ y → Stored env y) ∧
        (∀ (j : Nat) (hj : j < n),
          ∀ s, (leaves[j]'(Nat.lt_of_lt_of_le hj hn)).S s → Stored env s) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨env₀, hInv₀, fun _ hy => hy, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hle
      have hm : m < leaves.length := Nat.lt_of_succ_le hle
      obtain ⟨envM, hInvM, hMono0M, hPrevM⟩ := ih (Nat.le_of_lt hm)
      have hAsmsM : ∀ a, leaves[m].A a → Stored envM a := by
        intro a ha
        rcases h.discharged m hm a ha with hAroot | ⟨j, hj, hSj⟩
        · exact hMono0M a (hRootAsms a hAroot)
        · exact hPrevM j hj a hSj
      obtain ⟨envNext, hInvNext, hMonoMNext, hSeedsM⟩ := hStep m hm envM hInvM hAsmsM
      refine ⟨envNext, hInvNext, fun y hy => hMonoMNext y (hMono0M y hy), fun j hj s hs => ?_⟩
      by_cases hjm : j < m
      · exact hMonoMNext s (hPrevM j hjm s hs)
      · have hjeq : j = m := by omega
        subst hjeq
        exact hSeedsM s hs
  obtain ⟨envFin, hInvFin, hMono0Fin, hAllFin⟩ := hPrefix leaves.length (Nat.le_refl _)
  refine ⟨envFin, hInvFin, hMono0Fin, fun x hx => ?_⟩
  obtain ⟨k, hk, hSk⟩ := (h.subjects_iff x).mp hx
  exact hAllFin k hk x hSk

/-- **Deriving positional `dag_closed` directly from `TreeOrderDischarged` at `Aroot = ∅`.**
Any list `entries` whose `(seeds, asms)` pairs match a `TreeOrderDischarged` list with empty root
assumptions automatically satisfies strict left-to-right `dag_closed` — retiring assumed
topological-sort / Kahn-order preconditions. -/
theorem dagClosed_list_of_treeOrderDischarged {α E : Type}
    (entries : List E) (seedsOf asmsOf : E → List α)
    {Sroot : α → Prop}
    (h : TreeOrderDischarged
      (entries.map fun e => ⟨fun x => x ∈ seedsOf e, fun x => x ∈ asmsOf e⟩)
      Sroot (fun _ => False)) :
    ∀ (k : Nat) (hk : k < entries.length),
      ∀ x ∈ asmsOf entries[k],
        ∃ (j : Nat) (hj : j < entries.length), j < k ∧ x ∈ seedsOf entries[j] := by
  intro k hk x hx
  have hkMap : k < (entries.map fun e =>
      (⟨fun z => z ∈ seedsOf e, fun z => z ∈ asmsOf e⟩ : OrderedLeaf α)).length := by
    simpa using hk
  have hxMap : (entries.map fun e =>
      (⟨fun z => z ∈ seedsOf e, fun z => z ∈ asmsOf e⟩ : OrderedLeaf α))[k].A x := by
    simpa using hx
  rcases h.discharged k hkMap x hxMap with hFalse | ⟨j, hj, hSj⟩
  · exact False.elim hFalse
  · have hjE : j < entries.length := Nat.lt_trans hj hk
    refine ⟨j, hjE, hj, ?_⟩
    simpa using hSj

/-! ## Section 3: 19-Shape Tree-Order Extraction (Including Shapes 6–9, 15, and 16 `Catalog`) -/

/-- Leaf-level validity predicate carried by every leaf extracted from a `.checkEnv` derivation. -/
def CheckEnvLeafOk {α β γ δ ε κ ι : Type} (sem : AggrSemantics α β γ δ ε κ ι)
    (mode : ValidatorMode δ) (Ax : β → Prop) (EvalA : γ → Prop) (Linked : ι → Prop)
    (leaf : OrderedLeaf α) : Prop :=
  (mode.bindingCond sem.BindingValid →
    ∀ x, leaf.S x → sem.Checked mode.bindingOf Ax EvalA Linked x) ∧
  (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y)

private theorem checkEnvLeafOk_mono_ax {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι} {mode : ValidatorMode δ}
    {Ax₁ Ax₂ : β → Prop} {EvalA : γ → Prop} {Linked : ι → Prop} {leaf : OrderedLeaf α}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (h : CheckEnvLeafOk sem mode Ax₁ EvalA Linked leaf) :
    CheckEnvLeafOk sem mode Ax₂ EvalA Linked leaf :=
  ⟨fun hCond x hx => sem.checked_mono_ax hSub (h.1 hCond x hx), h.2⟩

/-- Node-level tree-order invariant across all 6 `AggrNodeStmt` variants — including **Shape 16
`Catalog`**, where EVERY catalog member `(b, S, Ax)` carries its own ordered leaf list satisfying
`TreeOrderDischarged leaves S (fun _ => False)`! -/
def AggrNodeTreeOrder {α β γ δ ε κ ι : Type} (sem : AggrSemantics α β γ δ ε κ ι) :
    AggrNodeStmt α β γ δ ε κ ι → Prop
  | .checkEnv mode S A Ax EvalA Linked =>
      ∃ leaves : List (OrderedLeaf α),
        TreeOrderDischarged leaves S A ∧
        ∀ leaf ∈ leaves, CheckEnvLeafOk sem mode Ax EvalA Linked leaf
  | .rangeStmt batchId lo hi r =>
      lo ≤ hi ∧ r = rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi
  | .bindingStmt b => sem.BindingValid b
  | .catalogStmt members =>
      ∀ b S Ax, members (b, S, Ax) →
        ∃ leaves : List (OrderedLeaf α),
          TreeOrderDischarged leaves S (fun _ => False) ∧
          ∀ leaf ∈ leaves,
            (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) ∧
            (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y)
  | .dynamicLinkStmt stmt => sem.DynamicLinkValid stmt
  | .evalDischargerStmt b Ax e => sem.EvalValid b Ax e

private theorem validatorMode_bindingCond_of_discharged' {δ : Type}
    {BindingValid : δ → Prop} {mode : ValidatorMode δ}
    (h : mode.isBindingDischarged = true) : mode.bindingCond BindingValid := by
  cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.bindingCond] at h ⊢

private theorem validatorMode_dischargeAllEvals_props' {δ : Type}
    {mode outMode : ValidatorMode δ} (h : mode.dischargeAllEvals = some outMode) :
    outMode.bindingOf = mode.bindingOf ∧
    ∀ (BindingValid : δ → Prop), outMode.bindingCond BindingValid → mode.bindingCond BindingValid := by
  cases mode <;> simp [ValidatorMode.dischargeAllEvals] at h
  · subst h; exact ⟨rfl, fun _ _ => trivial⟩
  · subst h; exact ⟨rfl, fun _ hb => hb⟩
  · subst h; exact ⟨rfl, fun _ _ => trivial⟩
  · subst h; exact ⟨rfl, fun _ hb => hb⟩

/-- **Derived Tree-Order Acyclicity Across All 19 Shapes (`aggrDerivation19_treeOrder`).**
Every node derived by `AggrDerivation19` (including Shapes `6–9` structural joins, Shape `15`
cross-binding joins, and Shape `16` `Catalog` unions) satisfies `AggrNodeTreeOrder`, with ZERO
`WellFounded sem.Dep` and ZERO leaf-local well-foundedness hypotheses. -/
theorem aggrDerivation19_treeOrder {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {stmt : AggrNodeStmt α β γ δ ε κ ι}
    (h : AggrDerivation19 sem batchClaim stmt) :
    AggrNodeTreeOrder sem stmt := by
  induction h with
  | leaf hLeaf =>
    exact ⟨[⟨_, _⟩], treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨hLeaf.checked_under_cond, hLeaf.closed⟩⟩
  | bindingLeaf hb => exact hb
  | evalDischargerLeaf he => exact he
  | wrap _ ih => exact ih
  | pairFlat _ _ _ hJoin hAx ihL ihR =>
    obtain ⟨leavesL, hOrdL, hOkL⟩ := ihL
    obtain ⟨leavesR, hOrdR, hOkR⟩ := ihR
    refine ⟨leavesL ++ leavesR, treeOrderDischarged_join hOrdL hOrdR hJoin, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.left_sub ha) (hOkL leaf hL)
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.right_sub ha) (hOkR leaf hR)
  | pairStructural _ _ _ hJoin hAx ihL ihR =>
    obtain ⟨leavesL, hOrdL, hOkL⟩ := ihL
    obtain ⟨leavesR, hOrdR, hOkR⟩ := ihR
    refine ⟨leavesL ++ leavesR, treeOrderDischarged_structuralJoin hOrdL hOrdR hJoin,
      fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.left_sub ha) (hOkL leaf hL)
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.right_sub ha) (hOkR leaf hR)
  | rangeLeaf hle => exact ⟨hle, rfl⟩
  | rangeJoin _ _ ihL ihR =>
    obtain ⟨h1, hrL⟩ := ihL
    obtain ⟨h2, hrR⟩ := ihR
    exact ⟨Nat.le_trans h1 h2, by rw [hrL, hrR, rangeSum_append sem.residualMonoid _ h1 h2]⟩
  | rangeRoot _ _ hZero hClaim ih =>
    obtain ⟨_, hr⟩ := ih
    rw [hr] at hZero
    obtain ⟨hChk, hCl⟩ := sem.batch_balance_sound _ _ _ _ _ _ hZero batchClaim hClaim
    exact ⟨[⟨_, _⟩], treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨hChk, hCl⟩⟩
  | dischargeBinding _ _ ihC ihB =>
    obtain ⟨leaves, hOrd, hOk⟩ := ihC
    exact ⟨leaves, hOrd, fun leaf hmem =>
      ⟨fun _ => (hOk leaf hmem).1 ihB, (hOk leaf hmem).2⟩⟩
  | crossBinding _ _ hDisL hDisR hClsL hClsR hSubj hAx ihL ihR =>
    obtain ⟨leavesL, hOrdL, hOkL⟩ := ihL
    obtain ⟨leavesR, hOrdR, hOkR⟩ := ihR
    refine ⟨leavesL ++ leavesR, treeOrderDischarged_closedUnion hOrdL hOrdR hSubj,
      fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · refine ⟨fun _ x hx => ?_, (hOkL leaf hL).2⟩
      have hC := (hOkL leaf hL).1 (validatorMode_bindingCond_of_discharged' hDisL) x hx
      rcases hClsL with hEq | hlc
      · subst hEq
        exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) (sem.checked_to_class hlc hC)
    · refine ⟨fun _ x hx => ?_, (hOkR leaf hR).2⟩
      have hC := (hOkR leaf hR).1 (validatorMode_bindingCond_of_discharged' hDisR) x hx
      rcases hClsR with hEq | hlc
      · subst hEq
        exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) (sem.checked_to_class hlc hC)
  | catalogJoin _ _ hSideL hSideR hUnion ihL ihR =>
    intro b S Ax hMem
    rcases (hUnion (b, S, Ax)).mp hMem with hL | hR
    · rcases hSideL with ⟨mode, SL, AxL, rfl, hDis, hIff⟩ | rfl
      · have heq := (hIff (b, S, Ax)).mp hL
        cases heq
        obtain ⟨leaves, hOrd, hOk⟩ := ihL
        exact ⟨leaves, hOrd, fun leaf hmem =>
          ⟨(hOk leaf hmem).1 (validatorMode_bindingCond_of_discharged' hDis), (hOk leaf hmem).2⟩⟩
      · exact ihL b S Ax hL
    · rcases hSideR with ⟨mode, SR, AxR, rfl, hDis, hIff⟩ | rfl
      · have heq := (hIff (b, S, Ax)).mp hR
        cases heq
        obtain ⟨leaves, hOrd, hOk⟩ := ihR
        exact ⟨leaves, hOrd, fun leaf hmem =>
          ⟨(hOk leaf hmem).1 (validatorMode_bindingCond_of_discharged' hDis), (hOk leaf hmem).2⟩⟩
      · exact ihR b S Ax hR
  | dynamicLink hDL => exact hDL
  | dischargeEvalStep hStep _ _ hRem hAx ihC ihE =>
    obtain ⟨leaves, hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, _, hBindEq, hCondImp⟩ := validatorMode_toMode2Partial_props hStep
    refine ⟨leaves, hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    have hC1 := sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)
    have hE1 := sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE
    exact sem.checked_discharge_eval hRem hE1 hC1
  | dischargeEvalAll hTrans _ _ hRem hAx ihC ihE =>
    obtain ⟨leaves, hOrd, hOk⟩ := ihC
    obtain ⟨hBindEq, hCondImp⟩ := validatorMode_dischargeAllEvals_props' hTrans
    refine ⟨leaves, hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    have hC1 := sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)
    have hE1 := sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE
    exact sem.checked_discharge_eval hRem hE1 hC1
  | dischargeEvalViaDynamicLink hToLnk _ _ hRem hRec hMerge ihC ihDL =>
    obtain ⟨leaves, hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, hBindEq, hCondImp⟩ := validatorMode_toLinkedMode_props hToLnk
    refine ⟨leaves, hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    exact sem.checked_discharge_eval_via_link hRem ihDL hRec hMerge
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)

/-- **Computable in-order leaf list of an `AcceptedAggrTree`.** -/
def inOrderCheckEnvLeaves
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTree sem batchClaim stmt → List (OrderedLeaf Address)
  | @AcceptedAggrTree.leaf _ _ _ S A _ _ _ _ => [⟨S, A⟩]
  | .bindingLeaf _ _ => []
  | .evalDischargerLeaf _ _ => []
  | .wrap _ _ t => inOrderCheckEnvLeaves t
  | .pairFlat _ _ _ _ _ tL tR _ _ => inOrderCheckEnvLeaves tL ++ inOrderCheckEnvLeaves tR
  | .pairStructural _ _ _ _ _ tL tR _ _ => inOrderCheckEnvLeaves tL ++ inOrderCheckEnvLeaves tR
  | .rangeLeaf _ _ _ => []
  | .rangeJoin _ _ _ _ => []
  | @AcceptedAggrTree.rangeRoot _ _ _ _ _ S A _ _ _ _ _ _ _ => [⟨S, A⟩]
  | .dischargeBinding _ _ _ tC _ => inOrderCheckEnvLeaves tC
  | .crossBinding _ _ tL tR _ _ _ _ _ _ => inOrderCheckEnvLeaves tL ++ inOrderCheckEnvLeaves tR
  | .catalogJoin _ _ _ _ _ _ _ => []
  | .dynamicLink _ _ _ _ _ _ _ _ => []
  | .dischargeEvalStep _ _ _ tC _ _ _ => inOrderCheckEnvLeaves tC
  | .dischargeEvalAll _ _ _ tC _ _ _ => inOrderCheckEnvLeaves tC
  | .dischargeEvalViaDynamicLink _ _ _ tC _ _ _ _ => inOrderCheckEnvLeaves tC

/-- Every `.checkEnv` `AcceptedAggrTree` satisfies `TreeOrderDischarged` on its computable
in-order leaf list `inOrderCheckEnvLeaves t`, and every leaf in that list satisfies
`CheckEnvLeafOk` — proved directly by structural recursion on `t` with ZERO `WellFounded`. -/
theorem acceptedAggrTree_checkEnv_treeOrder
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim stmt) :
    match stmt with
    | .checkEnv mode S A Ax EvalA Linked =>
        TreeOrderDischarged (inOrderCheckEnvLeaves t) S A ∧
        ∀ leaf ∈ inOrderCheckEnvLeaves t, CheckEnvLeafOk sem mode Ax EvalA Linked leaf
    | .rangeStmt batchId lo hi r =>
        lo ≤ hi ∧ r = rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi
    | .bindingStmt b => sem.BindingValid b
    | .catalogStmt members =>
        ∀ b S Ax, members (b, S, Ax) →
          ∃ leaves : List (OrderedLeaf Address),
            TreeOrderDischarged leaves S (fun _ => False) ∧
            ∀ leaf ∈ leaves,
              (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) ∧
              (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y)
    | .dynamicLinkStmt s => sem.DynamicLinkValid s
    | .evalDischargerStmt b Ax e => sem.EvalValid b Ax e := by
  induction t with
  | leaf _ hLeaf =>
    exact ⟨treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [inOrderCheckEnvLeaves, List.mem_singleton] at hmem
      subst hmem
      exact ⟨hLeaf.checked_under_cond, hLeaf.closed⟩⟩
  | bindingLeaf _ hb => exact hb
  | evalDischargerLeaf _ he => exact he
  | @wrap stmt' _ _ _ ih => cases stmt' <;> exact ih
  | pairFlat _ _ _ _ _ _ _ hJoin hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_join hOrdL hOrdR hJoin, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.left_sub ha) (hOkL leaf hL)
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.right_sub ha) (hOkR leaf hR)
  | pairStructural _ _ _ _ _ _ _ hJoin hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_structuralJoin hOrdL hOrdR hJoin, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.left_sub ha) (hOkL leaf hL)
    · exact checkEnvLeafOk_mono_ax (fun _ ha => hAx.right_sub ha) (hOkR leaf hR)
  | rangeLeaf _ hle _ => exact ⟨hle, rfl⟩
  | rangeJoin _ _ _ _ ihL ihR =>
    obtain ⟨h1, hrL⟩ := ihL
    obtain ⟨h2, hrR⟩ := ihR
    exact ⟨Nat.le_trans h1 h2, by rw [hrL, hrR, rangeSum_append sem.residualMonoid _ h1 h2]⟩
  | rangeRoot _ _ _ hZero hClaim ih =>
    obtain ⟨_, hr⟩ := ih
    rw [hr] at hZero
    obtain ⟨hChk, hCl⟩ := sem.batch_balance_sound _ _ _ _ _ _ hZero batchClaim hClaim
    exact ⟨treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [inOrderCheckEnvLeaves, List.mem_singleton] at hmem
      subst hmem
      exact ⟨hChk, hCl⟩⟩
  | dischargeBinding _ _ _ _ _ ihC ihB =>
    obtain ⟨hOrd, hOk⟩ := ihC
    exact ⟨hOrd, fun leaf hmem => ⟨fun _ => (hOk leaf hmem).1 ihB, (hOk leaf hmem).2⟩⟩
  | crossBinding _ _ _ _ hDisL hDisR hClsL hClsR hSubj hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_closedUnion hOrdL hOrdR hSubj, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · refine ⟨fun _ x hx => ?_, (hOkL leaf hL).2⟩
      have hC := (hOkL leaf hL).1 (validatorMode_bindingCond_of_discharged' hDisL) x hx
      rcases hClsL with hEq | hlc
      · subst hEq
        exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) (sem.checked_to_class hlc hC)
    · refine ⟨fun _ x hx => ?_, (hOkR leaf hR).2⟩
      have hC := (hOkR leaf hR).1 (validatorMode_bindingCond_of_discharged' hDisR) x hx
      rcases hClsR with hEq | hlc
      · subst hEq
        exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) (sem.checked_to_class hlc hC)
  | catalogJoin _ _ tL tR hSideL hSideR hUnion ihL ihR =>
    intro b S Ax hMem
    rcases (hUnion (b, S, Ax)).mp hMem with hL | hR
    · rcases hSideL with ⟨mode, SL, AxL, hEq, hDis, hIff⟩ | hEq
      · subst hEq
        have heq := (hIff (b, S, Ax)).mp hL
        cases heq
        obtain ⟨hOrd, hOk⟩ := ihL
        exact ⟨inOrderCheckEnvLeaves tL, hOrd, fun leaf hmem =>
          ⟨(hOk leaf hmem).1 (validatorMode_bindingCond_of_discharged' hDis), (hOk leaf hmem).2⟩⟩
      · subst hEq
        exact ihL b S Ax hL
    · rcases hSideR with ⟨mode, SR, AxR, hEq, hDis, hIff⟩ | hEq
      · subst hEq
        have heq := (hIff (b, S, Ax)).mp hR
        cases heq
        obtain ⟨hOrd, hOk⟩ := ihR
        exact ⟨inOrderCheckEnvLeaves tR, hOrd, fun leaf hmem =>
          ⟨(hOk leaf hmem).1 (validatorMode_bindingCond_of_discharged' hDis), (hOk leaf hmem).2⟩⟩
      · subst hEq
        exact ihR b S Ax hR
  | dynamicLink _ _ _ _ _ _ _ hDL => exact hDL
  | dischargeEvalStep _ _ hStep _ _ hRem hAx ihC ihE =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, _, hBindEq, hCondImp⟩ := validatorMode_toMode2Partial_props hStep
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    have hC1 := sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)
    have hE1 := sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE
    exact sem.checked_discharge_eval hRem hE1 hC1
  | dischargeEvalAll _ _ hTrans _ _ hRem hAx ihC ihE =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨hBindEq, hCondImp⟩ := validatorMode_dischargeAllEvals_props' hTrans
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    have hC1 := sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)
    have hE1 := sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE
    exact sem.checked_discharge_eval hRem hE1 hC1
  | dischargeEvalViaDynamicLink _ _ hToLnk _ _ hRem hRec hMerge ihC ihDL =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, hBindEq, hCondImp⟩ := validatorMode_toLinkedMode_props hToLnk
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    exact sem.checked_discharge_eval_via_link hRem ihDL hRec hMerge
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)

/-! ## Section 4: End-to-End Tree-Order Soundness (Zero `WellFounded sem.Dep`) -/

/-- **Conditional 19-Shape Soundness Across ALL 11 Validator Modes (Zero `WellFounded`).**
Given ANY `.checkEnv mode S A Ax EvalA Linked` derivation (open assumptions `A`, open `Ax`,
open `EvalA`, open `Linked`, any of the 11 validator modes), if:
1. `hCond : mode.bindingCond sem.BindingValid` holds,
2. every open root assumption satisfies `Valid` (`hRootAsms : ∀ a, A a → Valid a`), and
3. each checked leaf transfers `Valid` from its assumptions to its subjects (`hLeafStep`),
then EVERY root subject `x ∈ S` satisfies `Valid x` — with ZERO `WellFounded sem.Dep`. -/
theorem aggrDerivation19_checkEnv_conditional_sound_treeOrder
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {mode : ValidatorMode δ} {S A : α → Prop} {Ax : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    {Valid : α → Prop}
    (hCond : mode.bindingCond sem.BindingValid)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : OrderedLeaf α),
      (∀ x, leaf.S x → sem.Checked mode.bindingOf Ax EvalA Linked x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (hDeriv : AggrDerivation19 sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    ∀ x, S x → Valid x := by
  obtain ⟨leaves, hOrd, hOk⟩ := aggrDerivation19_treeOrder hDeriv
  exact treeOrderDischarged_conditional_sound hOrd hRootAsms fun k hk hAsms =>
    let hLeaf := hOk leaves[k] (List.getElem_mem hk)
    hLeafStep leaves[k] (hLeaf.1 hCond) hLeaf.2 hAsms

/-- **Unconditional 19-Shape `CheckEnv` Soundness by Tree Order (Zero `WellFounded`).**
Specializes to closed roots (`A = ∅`, `EvalA = ∅`, `Linked = ∅`) with `mode.isBindingDischarged = true`
(validators `3` and `5`). -/
theorem aggrDerivation19_checkEnv_unconditional_sound_treeOrder
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    (hLeafStep : ∀ b Ax (leaf : OrderedLeaf α),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {mode : ValidatorMode δ} {S : α → Prop} {Ax : β → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    ∀ x, S x → Valid mode.bindingOf Ax x :=
  aggrDerivation19_checkEnv_conditional_sound_treeOrder
    (validatorMode_bindingCond_of_discharged' hDis)
    (fun _ hF => False.elim hF)
    (fun leaf hC hCl hA => hLeafStep mode.bindingOf Ax leaf hC hCl hA)
    hDeriv

/-- **Shape 16 `Catalog` Soundness by Derived Tree Order (Zero `WellFounded`).**
Every member `(b, S, Ax)` of a derived `.catalogStmt members` root satisfies `Valid b Ax x` for
all `x ∈ S`, derived purely from positional tree order inside each catalog member. -/
theorem aggrDerivation19_catalog_sound_treeOrder
    {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    (hLeafStep : ∀ b Ax (leaf : OrderedLeaf α),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {members : (δ × (α → Prop) × (β → Prop)) → Prop}
    (hDeriv : AggrDerivation19 sem batchClaim (.catalogStmt members)) :
    ∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x := by
  have hCat := aggrDerivation19_treeOrder hDeriv
  intro b S Ax hMem
  obtain ⟨leaves, hOrd, hOk⟩ := hCat b S Ax hMem
  exact treeOrderDischarged_unconditional_sound hOrd fun k hk hAsms =>
    let hLeaf := hOk leaves[k] (List.getElem_mem hk)
    hLeafStep b Ax leaves[k] hLeaf.1 hLeaf.2 hAsms

/-! ## Section 5: Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_join

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_antiCycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_antiCycle

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_twoShard_cycle_impossible' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_twoShard_cycle_impossible

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_firstOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_firstOwner

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_conditional_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_conditional_sound

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.treeOrderDischarged_stateful_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeOrderDischarged_stateful_glue

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.dagClosed_list_of_treeOrderDischarged' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms dagClosed_list_of_treeOrderDischarged

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_treeOrder

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.acceptedAggrTree_checkEnv_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTree_checkEnv_treeOrder

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_checkEnv_conditional_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_checkEnv_conditional_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_checkEnv_unconditional_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_checkEnv_unconditional_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.HashAcyclicity.aggrDerivation19_catalog_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation19_catalog_sound_treeOrder

end Ix.Cert.Aggr.HashAcyclicity

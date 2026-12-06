import Aiur.Optimized.Grouping.Memo
import Aiur.Optimized.Vectorize.Plan
import Aiur.Circuit.CheckerCompleteness

/-!
# Forward Completeness of `Grouping.Plan.checkMemo` and `VectorizedPlan.checkMemo`

Closes the forward completeness link (`S7-03` link 3) from any finite circuit
derivation `Circuit.Derivation source rom root` (and any `Circuit.MemoDerivation`)
through row-activation (`Activation.compile`), certified chip grouping
(`Grouping.Checked` / `Grouping.Plan`), and horizontal single-chip vectorization
(`Vectorize.VectorizedPlan`):

1. **Row extraction from `ActivatedLocalRule` (`Plan.inspectRow_of_activatedLocalRule`):**
   Given distinct physical circuit names across `plan.singles` and `plan.groups`,
   every active single-chip rule (`Activation.ActiveRule`) and every certified
   grouped-layout rule (`Layout.RowRule`) produces a concrete physical `Row F`
   accepted by `plan.inspectRow` and `plan.weigh`.
2. **Tree-to-weighted-rows balance (`Derivation.nodeCount`, `Plan.checkMemo_complete`):**
   Every finite `Circuit.Derivation source rom root` flattens into an accepted
   `List (WeightedRow F)` with `rows.length = tree.nodeCount` and
   `plan.checkMemo rom root rows = .ok ()`, plus a unit-multiplicity variant
   (`Plan.checkMemo_complete_unit`) with `rows.length ≤ tree.nodeCount` and an
   exact `MemoDerivation` characterization (`Plan.checkMemo_iff_memoDerives`).
3. **Vectorized lifting (`VectorizedPlan.checkMemo_complete_of_derivation`):**
   Composes `Plan.checkMemo_complete` with `VectorizedPlan.packWeightedRows_complete`
   to produce an accepted `List (VecPlanRow F)` with physical row count
   `vrows.length ≤ tree.nodeCount` and weighted logical row count
   `vplan.weightedRowCount vrows ≤ tree.nodeCount + (vplan.entries.map fun e => e.lanes - 1).sum`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option autoImplicit false

/-! ## 1. Dynamic Node Count of Finite Circuit Derivations -/

namespace Aiur.Circuit

variable {F : Type} [Field F] [DecidableEq F] {rom : WireROM F}

mutual
  /-- Count of dynamic `.node` rule occurrences in a finite derivation tree.
  Fixed table leaves contribute `0`. -/
  def Derivation.nodeCount {source : System F} {root : Message F} :
      Derivation source rom root → Nat
    | .node _ _ _ _ children => 1 + children.nodeCount
    | .table _ => 0

  /-- Total count of dynamic `.node` rule occurrences across a premise forest. -/
  def Derivations.nodeCount {source : System F} {roots : List (Message F)} :
      Derivations source rom roots → Nat
    | .nil => 0
    | .cons head tail => head.nodeCount + tail.nodeCount
end

theorem Derivation.nodeCount_eq_rows_length {source : System F} {root : Message F}
    (tree : Derivation source rom root) : tree.nodeCount = tree.rows.length := by
  induction tree using Derivation.rec
    (motive_2 := fun _ forest => forest.nodeCount = forest.rows.length) with
  | node _ _ _ _ _ ih =>
      simp only [Derivation.nodeCount, Derivation.rows, List.length_cons, ih]
      omega
  | table _ => rfl
  | nil => rfl
  | cons _ _ ihHead ihTail =>
      simp only [Derivations.nodeCount, Derivations.rows, List.length_append, ihHead, ihTail]

theorem Derivations.nodeCount_eq_rows_length {source : System F} {roots : List (Message F)}
    (forest : Derivations source rom roots) : forest.nodeCount = forest.rows.length := by
  cases forest with
  | nil => rfl
  | cons head tail =>
      simp only [Derivations.nodeCount, Derivations.rows, List.length_append,
        Derivation.nodeCount_eq_rows_length head, Derivations.nodeCount_eq_rows_length tail]
termination_by structural forest

end Aiur.Circuit

/-! ## 2. Row Extraction & `Grouping.Plan.checkMemo` Completeness -/

namespace Aiur.Optimized.Grouping

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

private theorem find?_eq_some_of_mem_nodup {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ {xs : List α} {x : α}, (xs.map key).Nodup → x ∈ xs →
      xs.find? (fun y => key y == key x) = some x
  | [], _, _, h => by cases h
  | y :: rest, x, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
      · have hne : key y ≠ key x := fun heq =>
          hnd.1 (List.mem_map.mpr ⟨x, htail, heq.symm⟩)
        simp [beq_false_of_ne hne, find?_eq_some_of_mem_nodup key hnd.2 htail]

private theorem find?_eq_none_of_not_mem_map {α β : Type} [DecidableEq β] (key : α → β)
    {xs : List α} {b : β} (hnot : b ∉ xs.map key) :
    xs.find? (fun y => key y == b) = none := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      have hne : key y ≠ b := Ne.symm hnot.1
      simp [beq_false_of_ne hne, ih hnot.2]

private theorem activeRules_map_some {α : Type} (xs : List α) :
    activeRules (xs.map some) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons head _ ih => exact .cons head ih

/-- Any row satisfying a certified group layout's `RowRule` is accepted by
`Layout.inspectRow`, returning the exact conclusion and active premises. -/
theorem Checked.inspectRow_of_rowRule {sources : List (Chip F)} {id : String → Except String Nat}
    (checked : Checked sources id) {rom : WireROM F} {root : Message F}
    {premises : List (Message F)} (rule : checked.layout.RowRule rom root premises) :
    ∃ row : Row F, row.chip = checked.layout.name ∧
      checked.layout.inspectRow rom row = .ok (some (root, premises)) := by
  obtain ⟨row, m, hchip, hwidth, hm, hvalid, hsel, hroot, hprem⟩ := rule
  refine ⟨row, hchip, ?_⟩
  unfold Layout.inspectRow
  have hshape : row.values.length = checked.layout.width ∧
      Satisfies checked.layout.constraints row.assignment := ⟨hwidth, hvalid.1⟩
  have hactNe0 : checked.layout.activation.denote row.assignment ≠ 0 := by
    rw [hvalid.2.1]
    exact one_ne_zero
  simp only [hshape, and_self, ↓reduceIte, hactNe0]
  cases hfind : checked.layout.members.find? (fun n => decide (row.assignment n.selector = 1)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind m hm
      simp [hsel] at hfalse
  | some n =>
      have hn : n ∈ checked.layout.members := List.mem_of_find?_eq_some hfind
      have hnsel : row.assignment n.selector = 1 := by
        simpa using List.find?_some hfind
      obtain ⟨k, _, _, hselectors⟩ :=
        checked.layout.select checked.certificate.shapes row.assignment hvalid.1 hvalid.2.1
      have hkm : k.selector = m.selector := by
        have h := hselectors m hm
        by_contra hne
        simp [selected, hne, hsel] at h
      have hkn : k.selector = n.selector := by
        have h := hselectors n hn
        by_contra hne
        simp [selected, hne, hnsel] at h
      have hnm : n = m := checked.certificate.unique n hn m hm (hkn.symm.trans hkm)
      subst hnm
      simp [hvalid, hroot, hprem]

variable {source : Circuit.System F} {id : String → Except String Nat}

/-- An active rule of an ungrouped single chip in `plan.singles` yields a physical row
accepted by `Plan.inspectRow`. -/
theorem Plan.inspectRow_of_activeRule (plan : Plan source id)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {c : Chip F} (hc : c ∈ plan.singles)
    {root : Message F} {premises : List (Message F)}
    (rule : Activation.ActiveRule c rom root premises) :
    ∃ row : Row F, row.chip = c.name ∧
      plan.inspectRow rom row = .ok (some (root, premises)) := by
  have hndSingles : (plan.singles.map Chip.name).Nodup := (List.nodup_append.mp distinct).1
  obtain ⟨row, hchip, hvalid, hact, hroot, hprem⟩ := rule
  refine ⟨row, hchip, ?_⟩
  have hfind : plan.singles.find? (·.name == row.chip) = some c := by
    rw [hchip]
    exact find?_eq_some_of_mem_nodup Chip.name hndSingles hc
  have hchk : (Activation.compile c).checkRow rom row = .ok (root, premises) :=
    Chip.checkRow_iff.mpr ⟨hvalid, Prod.ext hroot.symm hprem.symm⟩
  unfold Plan.inspectRow
  simp only [hfind, hchk, hact, ↓reduceIte]

/-- A row rule of a certified group in `plan.groups` yields a physical row accepted by
`Plan.inspectRow`. -/
theorem Plan.inspectRow_of_groupRowRule (plan : Plan source id)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {p : Packed F id} (hp : p ∈ plan.groups)
    {root : Message F} {premises : List (Message F)}
    (rule : p.checked.layout.RowRule rom root premises) :
    ∃ row : Row F, row.chip = p.checked.layout.name ∧
      plan.inspectRow rom row = .ok (some (root, premises)) := by
  obtain ⟨_, hndGroups, hdisj⟩ := List.nodup_append.mp distinct
  obtain ⟨row, hchip, hinsp⟩ := p.checked.inspectRow_of_rowRule rule
  refine ⟨row, hchip, ?_⟩
  have hnotSingle : row.chip ∉ plan.singles.map Chip.name := by
    rw [hchip]
    intro hmem
    exact hdisj _ hmem _ (List.mem_map.mpr ⟨p, hp, rfl⟩) rfl
  have hfindSingle : plan.singles.find? (·.name == row.chip) = none :=
    find?_eq_none_of_not_mem_map Chip.name hnotSingle
  have hfindGroup : plan.groups.find? (·.checked.layout.name == row.chip) = some p := by
    rw [hchip]
    exact find?_eq_some_of_mem_nodup (fun q : Packed F id => q.checked.layout.name) hndGroups hp
  unfold Plan.inspectRow
  simp only [hfindSingle, hfindGroup, hinsp]

/-- Every instance of `Plan.ActivatedLocalRule` yields a concrete physical row accepted
by `Plan.inspectRow`. -/
theorem Plan.inspectRow_of_activatedLocalRule (plan : Plan source id)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F} {premises : List (Message F)}
    (rule : plan.ActivatedLocalRule rom root premises) :
    ∃ row : Row F, plan.inspectRow rom row = .ok (some (root, premises)) := by
  rcases rule with ⟨c, hc, hrule⟩ | ⟨p, hp, hrule⟩
  · obtain ⟨row, _, hinsp⟩ := plan.inspectRow_of_activeRule distinct hc hrule
    exact ⟨row, hinsp⟩
  · obtain ⟨row, _, hinsp⟩ := plan.inspectRow_of_groupRowRule distinct hp hrule
    exact ⟨row, hinsp⟩

/-- Every instance of `Plan.ActivatedLocalRule` yields a concrete weighted row with any
chosen integer multiplicity accepted by `Plan.weigh` (in particular, unit weight `1`). -/
theorem Plan.weigh_of_activatedLocalRule (plan : Plan source id)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F} {premises : List (Message F)}
    (rule : plan.ActivatedLocalRule rom root premises) (weight : Int) :
    ∃ row : Row F, plan.weigh rom ⟨row, weight⟩ = .ok (some ((root, premises), weight)) := by
  obtain ⟨row, hinsp⟩ := plan.inspectRow_of_activatedLocalRule distinct rule
  exact ⟨row, by simp [Plan.weigh, hinsp]⟩

/-- Any locally valid source chip rule lifts through `Plan.localRule_iff`,
`Plan.activatedLocalRule_iff`, and `Plan.inspectRow_of_activatedLocalRule` to a physical
row accepted by `Plan.inspectRow`. -/
theorem Plan.inspectRow_of_sourceRule (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {chip : Chip F} {row : Row F}
    (found : source.findChip? row.chip = some chip) (valid : chip.ValidRow rom row) :
    ∃ physRow : Row F,
      plan.inspectRow rom physRow = .ok (some (chip.receive row, chip.premises row)) := by
  have name := System.findChip_name found
  have hlocal : plan.LocalRule rom (chip.receive row) (chip.premises row) :=
    (plan.localRule_iff rom _ _).mpr
      ⟨chip, by simpa [name] using found, row, name.symm, valid, rfl, rfl⟩
  have hact : plan.ActivatedLocalRule rom (chip.receive row) (chip.premises row) :=
    (plan.activatedLocalRule_iff activated rom _ _).mpr hlocal
  exact plan.inspectRow_of_activatedLocalRule distinct hact

private theorem Plan.weigh_of_inspectRows (plan : Plan source id) (rom : WireROM F)
    {rows : List (Row F)} {claims : List (RuleClaims (Message F))}
    (hrel : List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl)) rows claims)
    (demands : List (Message F)) :
    ∃ weighted : List (WeightedRow F),
      weighted.length = rows.length ∧
      weighted.mapM (plan.weigh rom) = .ok ((Balance.weigh demands claims).map some) := by
  induction hrel generalizing demands with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons row claim restRows restClaims head _ ih =>
      obtain ⟨weighted, hlen, hmap⟩ := ih (demands.filter fun c => decide (c ≠ claim.1))
      refine ⟨⟨row, (@List.count _ instBEqOfDecidableEq claim.1 demands : Int)⟩ :: weighted,
        by simp [hlen], ?_⟩
      apply mapM_ok_iff.mpr
      apply List.Forall₂.cons
      · simp only [Plan.weigh, head]
      · exact mapM_ok_iff.mp hmap

private theorem Plan.flatten_derivation (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F} (tree : Circuit.Derivation source rom root) :
    ∃ (rows : List (Row F)) (claims : List (RuleClaims (Message F))),
      rows.length = tree.nodeCount ∧
      List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl)) rows claims ∧
      (¬ source.MapClaim root → ∃ cl ∈ claims, cl.1 = root) ∧
      (∀ cl ∈ claims, ∀ m ∈ cl.2, ¬ source.MapClaim m → ∃ p ∈ claims, p.1 = m) := by
  induction tree using Derivation.rec
    (motive_2 := fun roots forest =>
      ∃ (rows : List (Row F)) (claims : List (RuleClaims (Message F))),
        rows.length = forest.nodeCount ∧
        List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl)) rows claims ∧
        (∀ r ∈ roots, ¬ source.MapClaim r → ∃ cl ∈ claims, cl.1 = r) ∧
        (∀ cl ∈ claims, ∀ m ∈ cl.2, ¬ source.MapClaim m → ∃ p ∈ claims, p.1 = m)) with
  | node chip row found valid children ih =>
      obtain ⟨childRows, childClaims, hlen, hrel, hroots, hclosed⟩ := ih
      obtain ⟨physRow, hinsp⟩ := plan.inspectRow_of_sourceRule activated distinct found valid
      refine ⟨physRow :: childRows, (chip.receive row, chip.premises row) :: childClaims,
        by simp [Derivation.nodeCount, hlen, Nat.add_comm],
        List.Forall₂.cons hinsp hrel,
        fun _ => ⟨(chip.receive row, chip.premises row), List.mem_cons_self, rfl⟩,
        fun cl hcl m hm hdyn => ?_⟩
      rcases List.mem_cons.mp hcl with rfl | hclTail
      · obtain ⟨p, hp, heq⟩ := hroots m hm hdyn
        exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩
      · obtain ⟨p, hp, heq⟩ := hclosed cl hclTail m hm hdyn
        exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩
  | table member =>
      exact ⟨[], [], rfl, .nil, (fun h => (h member).elim), (fun _ h => by cases h)⟩
  | nil =>
      exact ⟨[], [], rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons head tail ihHead ihTail =>
      obtain ⟨rows₁, claims₁, hlen₁, hrel₁, hroot₁, hclosed₁⟩ := ihHead
      obtain ⟨rows₂, claims₂, hlen₂, hrel₂, hroots₂, hclosed₂⟩ := ihTail
      refine ⟨rows₁ ++ rows₂, claims₁ ++ claims₂,
        by simp [Derivations.nodeCount, hlen₁, hlen₂],
        forall₂_append hrel₁ hrel₂,
        fun r hr hdyn => ?_,
        fun cl hcl m hm hdyn => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hrTail
        · obtain ⟨p, hp, heq⟩ := hroot₁ hdyn
          exact ⟨p, List.mem_append_left _ hp, heq⟩
        · obtain ⟨p, hp, heq⟩ := hroots₂ r hrTail hdyn
          exact ⟨p, List.mem_append_right _ hp, heq⟩
      · rcases List.mem_append.mp hcl with hcl₁ | hcl₂
        · obtain ⟨p, hp, heq⟩ := hclosed₁ cl hcl₁ m hm hdyn
          exact ⟨p, List.mem_append_left _ hp, heq⟩
        · obtain ⟨p, hp, heq⟩ := hclosed₂ cl hcl₂ m hm hdyn
          exact ⟨p, List.mem_append_right _ hp, heq⟩

/-- **Forward Completeness of `Grouping.Plan.checkMemo` (`Plan.checkMemo_complete`):**
every finite derivation tree `tree : Circuit.Derivation source rom root` over a
context-valid `(rom, root)` lifts through activation and certified grouping to a
weighted physical trace of exact length `tree.nodeCount` accepted by `plan.checkMemo`. -/
theorem Plan.checkMemo_complete (plan : Plan source id) (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (tree : Circuit.Derivation source rom root) :
    ∃ rows : List (WeightedRow F),
      rows.length = tree.nodeCount ∧
      plan.checkMemo rom root rows = .ok () := by
  obtain ⟨physRows, claims, hlen, hrel, hrootCov, hclosed⟩ :=
    plan.flatten_derivation activated distinct tree
  let demands := Balance.required (fun c => decide (source.MapClaim c)) root claims
  have covered : ∀ claim ∈ demands, ∃ provider ∈ claims, provider.1 = claim := by
    intro claim hmem
    obtain ⟨hused, hdyn⟩ := List.mem_filter.mp hmem
    have hdyn' : ¬ source.MapClaim claim := by simpa using hdyn
    rcases List.mem_cons.mp hused with rfl | hprem
    · exact hrootCov hdyn'
    · obtain ⟨cl, hcl, hm⟩ := List.mem_flatMap.mp hprem
      exact hclosed cl hcl claim hm hdyn'
  obtain ⟨weighted, hwLen, hwMap⟩ := plan.weigh_of_inspectRows rom hrel demands
  refine ⟨weighted, hwLen.trans hlen, ?_⟩
  have hzero : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
      (Balance.weigh demands claims)).isZero = true :=
    Balance.weigh_balanced covered
  unfold Plan.checkMemo
  simp only [ctx, hwMap, activeRules_map_some, hzero, ↓reduceIte]

/-- Alias for `Plan.checkMemo_complete` emphasizing derivation-tree input. -/
theorem Plan.checkMemo_complete_of_derivation (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (tree : Circuit.Derivation source rom root) :
    ∃ rows : List (WeightedRow F),
      rows.length = tree.nodeCount ∧
      plan.checkMemo rom root rows = .ok () :=
  plan.checkMemo_complete activated distinct ctx tree

private def PlanForestTrace (plan : Plan source id) (rom : WireROM F)
    (roots : List (Message F)) (bound : Nat) : Prop :=
  ∃ (rows : List (Row F)) (claims : List (RuleClaims (Message F))),
    rows.length ≤ bound ∧
    List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl)) rows claims ∧
    Balance.Forest (fun c => decide (source.MapClaim c)) roots claims

private theorem PlanForestTrace.append {plan : Plan source id} {rom : WireROM F}
    {left right : List (Message F)} {b₁ b₂ : Nat}
    (a : PlanForestTrace plan rom left b₁) (b : PlanForestTrace plan rom right b₂) :
    PlanForestTrace plan rom (left ++ right) (b₁ + b₂) := by
  obtain ⟨rows₁, claims₁, hlen₁, hrel₁, hbal₁⟩ := a
  obtain ⟨rows₂, claims₂, hlen₂, hrel₂, hbal₂⟩ := b
  exact ⟨rows₁ ++ rows₂, claims₁ ++ claims₂, by simp; omega,
    forall₂_append hrel₁ hrel₂, Balance.forest_append hbal₁ hbal₂⟩

private theorem Plan.forestTrace_of_derivation (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F} (tree : Circuit.Derivation source rom root) :
    PlanForestTrace plan rom [root] tree.nodeCount := by
  induction tree using Derivation.rec
    (motive_2 := fun roots forest => PlanForestTrace plan rom roots forest.nodeCount) with
  | node chip row found valid children ih =>
      by_cases hstatic : source.MapClaim (chip.receive row)
      · exact ⟨[], [], Nat.zero_le _, .nil, Balance.forest_static (by simp [hstatic])⟩
      · obtain ⟨childRows, childClaims, hlen, hrel, hbal⟩ := ih
        obtain ⟨physRow, hinsp⟩ := plan.inspectRow_of_sourceRule activated distinct found valid
        exact ⟨physRow :: childRows, (chip.receive row, chip.premises row) :: childClaims,
          by simp only [Derivation.nodeCount, List.length_cons]; omega,
          List.Forall₂.cons hinsp hrel,
          Balance.forest_node (by simp [hstatic]) hbal⟩
  | table member =>
      exact ⟨[], [], le_rfl, .nil, Balance.forest_static (by simp [member])⟩
  | nil =>
      exact ⟨[], [], le_rfl, .nil, Balance.forest_nil _⟩
  | cons _ _ ihHead ihTail =>
      exact ihHead.append ihTail

/-- Unit-multiplicity forward completeness of `Plan.checkMemo`: every finite derivation
tree yields an accepted trace with `rows.length ≤ tree.nodeCount` in which every
physical row has unit multiplicity `1` (static subtrees are discharged directly). -/
theorem Plan.checkMemo_complete_unit (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (tree : Circuit.Derivation source rom root) :
    ∃ rows : List (WeightedRow F),
      rows.length ≤ tree.nodeCount ∧
      (∀ w ∈ rows, w.multiplicity = 1) ∧
      plan.checkMemo rom root rows = .ok () := by
  obtain ⟨physRows, claims, hlen, hrel, hbal⟩ :=
    plan.forestTrace_of_derivation activated distinct tree
  let weighted : List (WeightedRow F) := physRows.map fun r => ⟨r, 1⟩
  have hmap : weighted.mapM (plan.weigh rom) =
      .ok ((claims.map fun cl => (cl, (1 : Int))).map some) := by
    apply mapM_ok_iff.mpr
    have hgo : ∀ {rs : List (Row F)} {cls : List (RuleClaims (Message F))},
        List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl)) rs cls →
        List.Forall₂ (fun w res => plan.weigh rom w = .ok res)
          (rs.map fun r => ⟨r, 1⟩) ((cls.map fun cl => (cl, (1 : Int))).map some) := by
      intro rs cls hr
      induction hr with
      | nil => exact .nil
      | @cons r cl _ _ head _ ih =>
          exact .cons (by simp [Plan.weigh, head]) ih
    exact hgo hrel
  have hzero : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
      (claims.map fun cl => (cl, (1 : Int)))).isZero = true := by
    have hperm : (Balance.required (fun c => decide (source.MapClaim c)) root claims).Perm
        (claims.map Prod.fst) := hbal
    simpa [Balance.accumulator, Accumulator.requires, List.map_map, Function.comp_def] using
      (Accumulator.unit_balance_iff
        (Balance.required (fun c => decide (source.MapClaim c)) root claims)
        (claims.map Prod.fst)).mpr hperm
  refine ⟨weighted, by simp [weighted, hlen], fun w hw => ?_, ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    rfl
  · unfold Plan.checkMemo
    simp only [ctx, hmap, activeRules_map_some, hzero, ↓reduceIte]

/-- Completeness of `Plan.checkMemo` from propositional `Circuit.Derives`. -/
theorem Plan.checkMemo_complete_derives (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (derived : Circuit.Derives source rom root) :
    ∃ rows : List (WeightedRow F), plan.checkMemo rom root rows = .ok () := by
  obtain ⟨tree⟩ := derived
  obtain ⟨rows, _, hcheck⟩ := plan.checkMemo_complete activated distinct ctx tree
  exact ⟨rows, hcheck⟩

/-- Completeness of `Plan.checkMemo` from `Plan.ActivatedDerives`. -/
theorem Plan.checkMemo_complete_of_activatedDerives (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (derived : plan.ActivatedDerives rom root) :
    ∃ rows : List (WeightedRow F), plan.checkMemo rom root rows = .ok () :=
  plan.checkMemo_complete_derives activated distinct ctx (plan.activatedDerives_sound activated derived)

private theorem chipClaims_length_eq_countP_isNode {rom : WireROM F}
    (rules : List (RuleInstance source rom)) :
    (RuleInstance.chipClaims rules).length = rules.countP RuleInstance.isNode := by
  induction rules with
  | nil => rfl
  | cons r rest ih =>
      cases r with
      | node _ _ _ _ => simp [RuleInstance.chipClaims, List.countP_cons, RuleInstance.isNode, ih]
      | table _ _ => simp [RuleInstance.chipClaims, RuleInstance.isNode, ih]

private theorem ofFn_countP_eq_card_filter {n : Nat} {α : Type} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun i : Fin n => p (f i) = true).card := by
  rw [← Finset.card_map (Fin.valEmbedding)]
  have hlen : (List.ofFn f).countP p = ((List.finRange n).filter (fun i => p (f i))).length := by
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [hlen]
  have hnodup : ((List.finRange n).filter (fun i => p (f i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : ((List.finRange n).filter (fun i => p (f i))).toFinset =
      Finset.univ.filter (fun i : Fin n => p (f i) = true) := by
    ext i
    simp
  rw [hset]
  simp

private theorem Plan.inspectRows_of_ruleInstances (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} (rules : List (RuleInstance source rom)) :
    ∃ rows : List (Row F),
      rows.length = (RuleInstance.chipClaims rules).length ∧
      List.Forall₂ (fun r cl => plan.inspectRow rom r = .ok (some cl))
        rows (RuleInstance.chipClaims rules) := by
  induction rules with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons rule rest ih =>
      obtain ⟨rows, hlen, hrel⟩ := ih
      cases rule with
      | table _ _ => exact ⟨rows, hlen, hrel⟩
      | node chip row found valid =>
          obtain ⟨physRow, hinsp⟩ := plan.inspectRow_of_sourceRule activated distinct found valid
          exact ⟨physRow :: rows, by simp [RuleInstance.chipClaims, hlen],
            List.Forall₂.cons hinsp hrel⟩

/-- **Memo-Graph Completeness (`Plan.checkMemo_complete_of_memoDerivation`):**
exact converse of `Plan.checkMemo_graph`, lifting any finite (possibly cyclic)
`Circuit.MemoDerivation source rom root` to an accepted trace of length `graph.rows.card`. -/
theorem Plan.checkMemo_complete_of_memoDerivation (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (graph : Circuit.MemoDerivation source rom root) :
    ∃ rows : List (WeightedRow F),
      rows.length = graph.rows.card ∧
      plan.checkMemo rom root rows = .ok () := by
  let rules := List.ofFn graph.node
  let claims := RuleInstance.chipClaims rules
  let demands := Balance.required (fun c => decide (source.MapClaim c)) root claims
  have covered : ∀ claim ∈ demands, ∃ provider ∈ claims, provider.1 = claim := by
    intro claim member
    obtain ⟨used, dynamic⟩ := List.mem_filter.mp member
    have dynamic : ¬ source.MapClaim claim := by simpa using dynamic
    have provided : ∃ i, (graph.node i).conclusion = claim := by
      rcases List.mem_cons.mp used with rfl | used
      · exact ⟨graph.root, graph.root_claim⟩
      · obtain ⟨srcClaim, member, premise⟩ := List.mem_flatMap.mp used
        obtain ⟨rule, present, same⟩ := RuleInstance.chipClaims_origin member
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp present
        have premise : claim ∈ (graph.node i).premises := by
          simpa [← same, RuleInstance.claims] using premise
        exact graph.premise_mem i premise
    obtain ⟨i, same⟩ := provided
    exact ⟨(graph.node i).claims,
      RuleInstance.dynamic_mem_chipClaims (List.mem_ofFn.mpr ⟨i, rfl⟩)
        (by simpa [same] using dynamic), same⟩
  obtain ⟨physRows, hlen, hrel⟩ := plan.inspectRows_of_ruleInstances activated distinct rules
  obtain ⟨weighted, hwLen, hwMap⟩ := plan.weigh_of_inspectRows rom hrel demands
  have hcard : claims.length = graph.rows.card := by
    change (RuleInstance.chipClaims (List.ofFn graph.node)).length = graph.rows.card
    rw [chipClaims_length_eq_countP_isNode, ofFn_countP_eq_card_filter]
    rfl
  refine ⟨weighted, hwLen.trans (hlen.trans hcard), ?_⟩
  have hzero : (Balance.accumulator (fun c => decide (source.MapClaim c)) root
      (Balance.weigh demands (RuleInstance.chipClaims rules))).isZero = true :=
    Balance.weigh_balanced covered
  unfold Plan.checkMemo
  simp only [ctx, hwMap, activeRules_map_some, hzero, ↓reduceIte]

/-- Exact equivalence between `Plan.checkMemo` acceptance and `Circuit.MemoDerives`
under `WellFormedActivation`, distinct circuit/group names, and valid context. -/
theorem Plan.checkMemo_iff_memoDerives (plan : Plan source id)
    (activated : plan.WellFormedActivation)
    (distinct : (plan.singles.map Chip.name ++ plan.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ()) :
    (∃ rows : List (WeightedRow F), plan.checkMemo rom root rows = .ok ()) ↔
      Circuit.MemoDerives source rom root := by
  constructor
  · rintro ⟨rows, hcheck⟩
    obtain ⟨graph, _⟩ := plan.checkMemo_graph activated hcheck
    exact ⟨graph⟩
  · rintro ⟨graph⟩
    obtain ⟨rows, _, hcheck⟩ := plan.checkMemo_complete_of_memoDerivation activated distinct ctx graph
    exact ⟨rows, hcheck⟩

end Aiur.Optimized.Grouping

/-! ## 3. Lifting to `VectorizedPlan.checkMemo` -/

namespace Aiur.Optimized.Vectorize

open Aiur Aiur.Circuit Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]
variable {source : Circuit.System F} {id : String → Except String Nat}

private theorem perm_filter_not_append_filter {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x => !p x) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
      cases hpx : p x with
      | false =>
          simp only [List.filter_cons, hpx, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
            List.cons_append]
          exact .cons x ih
      | true =>
          simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact List.perm_middle.trans (.cons x ih)

omit [Field F] [DecidableEq F] in
private theorem perm_vecPlanRow_partition_aux :
    ∀ (names : List String), names.Nodup → ∀ (vrows : List (VecPlanRow F)),
      (vrows.filter (fun
          | .scalar _ => true
          | .vectorized r _ => !names.contains r.chip) ++
        names.flatMap fun nm => vrows.filter (fun
          | .vectorized r _ => r.chip == nm
          | .scalar _ => false)).Perm vrows
  | [], _, vrows => by
      have hf : vrows.filter (fun
          | .scalar _ => true
          | .vectorized r _ => !([] : List String).contains r.chip) = vrows := by
        apply List.filter_eq_self.mpr
        intro r _
        cases r <;> rfl
      rw [hf, List.flatMap_nil, List.append_nil]
  | k :: ks, hnd, vrows => by
      simp only [List.nodup_cons] at hnd
      let restRows := vrows.filter (fun
        | .scalar _ => true
        | .vectorized r _ => !ks.contains r.chip)
      let isK : VecPlanRow F → Bool := fun
        | .vectorized r _ => r.chip == k
        | .scalar _ => false
      have hnotK : restRows.filter (fun r => !isK r) =
          vrows.filter (fun
            | .scalar _ => true
            | .vectorized r _ => !(k :: ks).contains r.chip) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro r _
        cases r with
        | scalar _ => rfl
        | vectorized row _ =>
            simp only [isK, List.contains_cons, Bool.not_or]
      have hyesK : restRows.filter isK = vrows.filter isK := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro r _
        cases r with
        | scalar _ => rfl
        | vectorized row _ =>
            simp only [isK]
            by_cases hEq : row.chip = k
            · subst hEq
              simp [hnd.1]
            · simp [beq_false_of_ne hEq]
      have hsplit : (vrows.filter (fun
          | .scalar _ => true
          | .vectorized r _ => !(k :: ks).contains r.chip) ++ vrows.filter isK).Perm restRows := by
        rw [← hnotK, ← hyesK]
        exact perm_filter_not_append_filter isK restRows
      rw [List.flatMap_cons, ← List.append_assoc]
      exact (hsplit.append_right _).trans (perm_vecPlanRow_partition_aux ks hnd.2 vrows)

private theorem find?_entries_eq_some (vplan : VectorizedPlan source id)
    (hnd : (vplan.entries.map (·.orig.name)).Nodup) {e : VectorizedSingle F}
    (he : e ∈ vplan.entries) :
    vplan.entries.find? (·.orig.name == e.orig.name) = some e := by
  have go : ∀ {xs : List (VectorizedSingle F)}, (xs.map (·.orig.name)).Nodup → e ∈ xs →
      xs.find? (·.orig.name == e.orig.name) = some e := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
        intro hndX hmem
        simp only [List.map_cons, List.nodup_cons] at hndX
        rcases List.mem_cons.mp hmem with rfl | htail
        · simp
        · have hne : x.orig.name ≠ e.orig.name := fun heq =>
            hndX.1 (List.mem_map.mpr ⟨e, htail, heq.symm⟩)
          simp [beq_false_of_ne hne, ih hndX.2 htail]
  exact go hnd he

private theorem lanesOf_eq_of_mem (vplan : VectorizedPlan source id)
    (hnd : (vplan.entries.map (·.orig.name)).Nodup) {e : VectorizedSingle F}
    (he : e ∈ vplan.entries) :
    vplan.lanesOf e.orig.name = e.lanes := by
  simp [VectorizedPlan.lanesOf, find?_entries_eq_some vplan hnd he]

private theorem sum_map_const_nat {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_flatMap_nat {α : Type} (f : α → List Nat) (xs : List α) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | @cons a b _ _ hab _ ih =>
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, hxy⟩ := ih htail
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem sum_map_le_sum_map {α : Type} {f g : α → Nat} (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx := hle x List.mem_cons_self
      have hrest := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem sum_map_add_nat {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem ceil_div_le_self {n k : Nat} (hk : 1 ≤ k) : (n + k - 1) / k ≤ n := by
  cases n with
  | zero =>
      have hlt : k - 1 < k := by omega
      simp [Nat.div_eq_of_lt hlt]
  | succ m =>
      have hle : m + 1 + k - 1 ≤ (m + 1) * k := by
        have h1 : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m)
        have h2 : m + 1 + k - 1 = m + k := by omega
        have h3 : (m + 1) * k = m * k + k := by rw [Nat.succ_mul]
        have h4 : m ≤ m * k := Nat.le_mul_of_pos_right m (by omega)
        omega
      calc (m + 1 + k - 1) / k ≤ ((m + 1) * k) / k := Nat.div_le_div_right hle
        _ = m + 1 := Nat.mul_div_cancel (m + 1) (by omega)

private theorem ceil_div_mul_le {n k : Nat} (hk : 1 ≤ k) :
    ((n + k - 1) / k) * k ≤ n + (k - 1) := by
  have h1 := Nat.div_mul_le_self (n + k - 1) k
  omega

/-- Exact physical row count of `VectorizedPlan.packWeightedRowsFromBase`:
unvectorized scalar/grouped rows plus `⌈N_e / e.lanes⌉` per vectorized chip `e`. -/
theorem VectorizedPlan.packWeightedRowsFromBase_length_eq (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (wrows : List (WeightedRow F)) :
    (vplan.packWeightedRowsFromBase wrows).length =
      (wrows.filter fun w => !(vplan.entries.map (·.orig.name)).contains w.row.chip).length +
      (vplan.entries.map fun e => (baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes).sum := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  unfold VectorizedPlan.packWeightedRowsFromBase
  simp only [List.length_append, List.length_map, List.length_flatMap]
  congr 1
  congr 1
  apply List.map_congr_left
  intro e he
  have hge2 : 2 ≤ e.lanes := (hv.2 e he).1.1.1.1.1.1
  exact chunkList_length (by omega) _

/-- Horizontal packing never increases the physical row count:
`(vplan.packWeightedRowsFromBase wrows).length ≤ wrows.length`. -/
theorem VectorizedPlan.packWeightedRowsFromBase_length_le (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (wrows : List (WeightedRow F)) :
    (vplan.packWeightedRowsFromBase wrows).length ≤ wrows.length := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  rw [vplan.packWeightedRowsFromBase_length_eq hvalid wrows]
  have hpart := perm_filter_partition (fun w : WeightedRow F => w.row.chip)
    (vplan.entries.map (·.orig.name)) hv.1 wrows
  have htot : (wrows.filter fun w => !(vplan.entries.map (·.orig.name)).contains w.row.chip).length +
      (vplan.entries.map fun e => baseChipRowCount e.orig.name wrows).sum = wrows.length := by
    have hlen := hpart.length_eq
    simp only [List.length_append, List.length_flatMap, List.flatMap_map] at hlen
    exact hlen
  have hsumLe :
      (vplan.entries.map fun e => (baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes).sum ≤
      (vplan.entries.map fun e => baseChipRowCount e.orig.name wrows).sum := by
    apply sum_map_le_sum_map
    intro e he
    have hge2 : 2 ≤ e.lanes := (hv.2 e he).1.1.1.1.1.1
    exact ceil_div_le_self (by omega)
  omega

/-- Exact weighted logical row count of `VectorizedPlan.packWeightedRowsFromBase` on any
accepted base trace: unvectorized rows contribute `1` each and each vectorized chip `e`
contributes `⌈N_e / e.lanes⌉ * e.lanes`. -/
theorem VectorizedPlan.packWeightedRowsFromBase_weightedRowCount_eq
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    {rom : WireROM F} {root : Message F} {wrows : List (WeightedRow F)}
    (hcheck : vplan.base.checkMemo rom root wrows = .ok ()) :
    vplan.weightedRowCount (vplan.packWeightedRowsFromBase wrows) =
      (wrows.filter fun w => !(vplan.entries.map (·.orig.name)).contains w.row.chip).length +
      (vplan.entries.map fun e =>
        ((baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes) * e.lanes).sum := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  have hnd : (vplan.entries.map (·.orig.name)).Nodup := hv.1
  set vrows := vplan.packWeightedRowsFromBase wrows
  obtain ⟨hvecCheck, hvecCounts⟩ := vplan.packWeightedRows_complete hvalid hcheck
  have hclosed : ∀ row mults, VecPlanRow.vectorized row mults ∈ vrows →
      row.chip ∈ vplan.entries.map (·.orig.name) := by
    intro row mults hmem
    unfold VectorizedPlan.checkMemo at hvecCheck
    cases hctx : source.checkContext rom root with
    | error _ => rw [hctx] at hvecCheck; cases hvecCheck
    | ok u =>
        cases u
        simp only [hctx] at hvecCheck
        cases hmap : vrows.mapM (vplan.weighRow rom) with
        | error _ => rw [hmap] at hvecCheck; cases hvecCheck
        | ok rowRules =>
            have hrel := mapM_ok_iff.mp hmap
            obtain ⟨_, _, hweigh⟩ := forall₂_mem_left hrel hmem
            unfold VectorizedPlan.weighRow at hweigh
            cases hf : vplan.entries.find? (·.orig.name == row.chip) with
            | none => simp [hf] at hweigh
            | some e =>
                have heMem := List.mem_of_find?_eq_some hf
                have heName : e.orig.name = row.chip := by simpa using List.find?_some hf
                exact List.mem_map.mpr ⟨e, heMem, heName⟩
  set scalars := vrows.filter (fun | .scalar _ => true | .vectorized _ _ => false)
  have hscalarFilter :
      vrows.filter (fun
        | .scalar _ => true
        | .vectorized r _ => !(vplan.entries.map (·.orig.name)).contains r.chip) = scalars := by
    apply List.filter_congr
    intro r hr
    cases r with
    | scalar _ => rfl
    | vectorized row mults =>
        have hmem := hclosed row mults hr
        simp only [Bool.not_eq_false']
        exact List.contains_iff_mem.mpr hmem
  have hperm : (scalars ++
      vplan.entries.flatMap fun e => vrows.filter (fun
        | .vectorized r _ => r.chip == e.orig.name
        | .scalar _ => false)).Perm vrows := by
    have hp := perm_vecPlanRow_partition_aux (vplan.entries.map (·.orig.name)) hnd vrows
    rw [hscalarFilter, List.flatMap_map] at hp
    exact hp
  have hlenPerm : vrows.length = scalars.length +
      (vplan.entries.map fun e => vecPlanPhysicalRowCount e.orig.name vrows).sum := by
    have h := hperm.symm.length_eq
    simp only [List.length_append, List.length_flatMap] at h
    exact h
  have hsumCounts :
      (vplan.entries.map fun e => vecPlanPhysicalRowCount e.orig.name vrows).sum =
      (vplan.entries.map fun e =>
        (baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes).sum := by
    congr 1
    apply List.map_congr_left
    intro e he
    exact hvecCounts e he
  have hlenDirect := vplan.packWeightedRowsFromBase_length_eq hvalid wrows
  have hscalarsLen : scalars.length =
      (wrows.filter fun w => !(vplan.entries.map (·.orig.name)).contains w.row.chip).length := by
    change vrows.length = _ at hlenDirect
    omega
  have hweightScalars : vplan.weightedRowCount scalars = scalars.length := by
    unfold VectorizedPlan.weightedRowCount
    have hmap1 : scalars.map vplan.laneWeight = scalars.map fun _ => 1 := by
      apply List.map_congr_left
      intro r hr
      have hf := (List.mem_filter.mp hr).2
      cases r with
      | scalar _ => rfl
      | vectorized _ _ => cases hf
    rw [hmap1, sum_map_const_nat, Nat.mul_one]
  have hweightBucket : ∀ e ∈ vplan.entries,
      vplan.weightedRowCount (vrows.filter fun
        | .vectorized r _ => r.chip == e.orig.name
        | .scalar _ => false) =
      ((baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes) * e.lanes := by
    intro e he
    unfold VectorizedPlan.weightedRowCount
    set bucket := vrows.filter fun
      | .vectorized r _ => r.chip == e.orig.name
      | .scalar _ => false
    have hmapE : bucket.map vplan.laneWeight = bucket.map fun _ => e.lanes := by
      apply List.map_congr_left
      intro r hr
      have hf := (List.mem_filter.mp hr).2
      cases r with
      | scalar _ => cases hf
      | vectorized row _ =>
          have hEq : row.chip = e.orig.name := beq_iff_eq.mp hf
          simp only [VectorizedPlan.laneWeight, hEq]
          exact lanesOf_eq_of_mem vplan hnd he
    rw [hmapE, sum_map_const_nat]
    exact congrArg (· * e.lanes) (hvecCounts e he)
  have hweightPerm : vplan.weightedRowCount vrows =
      vplan.weightedRowCount scalars +
      (vplan.entries.map fun e =>
        vplan.weightedRowCount (vrows.filter fun
          | .vectorized r _ => r.chip == e.orig.name
          | .scalar _ => false)).sum := by
    unfold VectorizedPlan.weightedRowCount
    have hsum := (hperm.symm.map vplan.laneWeight).sum_eq
    rw [hsum, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap_nat]
  rw [hweightPerm, hweightScalars, hscalarsLen]
  congr 1
  congr 1
  apply List.map_congr_left
  exact hweightBucket

/-- Explicit weighted logical row-count bound for horizontal packing:
each vectorized chip `e` adds at most `e.lanes - 1` silent tail padding lanes. -/
theorem VectorizedPlan.packWeightedRowsFromBase_weightedRowCount_le
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    {rom : WireROM F} {root : Message F} {wrows : List (WeightedRow F)}
    (hcheck : vplan.base.checkMemo rom root wrows = .ok ()) :
    vplan.weightedRowCount (vplan.packWeightedRowsFromBase wrows) ≤
      wrows.length + (vplan.entries.map fun e => e.lanes - 1).sum := by
  have hv := hvalid
  simp only [VectorizedPlan.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv
  rw [vplan.packWeightedRowsFromBase_weightedRowCount_eq hvalid hcheck]
  have hpart := perm_filter_partition (fun w : WeightedRow F => w.row.chip)
    (vplan.entries.map (·.orig.name)) hv.1 wrows
  have htot : (wrows.filter fun w => !(vplan.entries.map (·.orig.name)).contains w.row.chip).length +
      (vplan.entries.map fun e => baseChipRowCount e.orig.name wrows).sum = wrows.length := by
    have hlen := hpart.length_eq
    simp only [List.length_append, List.length_flatMap, List.flatMap_map] at hlen
    exact hlen
  have hsumLe :
      (vplan.entries.map fun e =>
        ((baseChipRowCount e.orig.name wrows + e.lanes - 1) / e.lanes) * e.lanes).sum ≤
      (vplan.entries.map fun e => baseChipRowCount e.orig.name wrows + (e.lanes - 1)).sum := by
    apply sum_map_le_sum_map
    intro e he
    have hge2 : 2 ≤ e.lanes := (hv.2 e he).1.1.1.1.1.1
    exact ceil_div_mul_le (by omega)
  rw [sum_map_add_nat] at hsumLe
  omega

/-- **Vectorized Plan Forward Completeness (`VectorizedPlan.checkMemo_complete_of_derivation`):**
composes `Grouping.Plan.checkMemo_complete` with `VectorizedPlan.packWeightedRows_complete`
to lift any finite `Circuit.Derivation source rom root` to an accepted `VectorizedPlan`
trace with physical row count `vrows.length ≤ tree.nodeCount` and weighted logical row count
`vplan.weightedRowCount vrows ≤ tree.nodeCount + (vplan.entries.map fun e => e.lanes - 1).sum`. -/
theorem VectorizedPlan.checkMemo_complete_of_derivation
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    (distinct : (vplan.base.singles.map Chip.name ++
      vplan.base.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (tree : Circuit.Derivation source rom root) :
    ∃ vrows : List (VecPlanRow F),
      vrows.length ≤ tree.nodeCount ∧
      vplan.weightedRowCount vrows ≤
        tree.nodeCount + (vplan.entries.map fun e => e.lanes - 1).sum ∧
      vplan.checkMemo rom root vrows = .ok () := by
  obtain ⟨wrows, hlen, hbaseCheck⟩ :=
    vplan.base.checkMemo_complete activated distinct ctx tree
  refine ⟨vplan.packWeightedRowsFromBase wrows, ?_, ?_, ?_⟩
  · exact (vplan.packWeightedRowsFromBase_length_le hvalid wrows).trans (le_of_eq hlen)
  · simpa only [hlen] using vplan.packWeightedRowsFromBase_weightedRowCount_le hvalid hbaseCheck
  · exact (vplan.packWeightedRows_complete hvalid hbaseCheck).1

/-- Forward completeness of `VectorizedPlan.checkMemo` from propositional `Circuit.Derives`. -/
theorem VectorizedPlan.checkMemo_complete
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    (distinct : (vplan.base.singles.map Chip.name ++
      vplan.base.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (derived : Circuit.Derives source rom root) :
    ∃ vrows : List (VecPlanRow F), vplan.checkMemo rom root vrows = .ok () := by
  obtain ⟨tree⟩ := derived
  obtain ⟨vrows, _, _, hcheck⟩ :=
    vplan.checkMemo_complete_of_derivation hvalid activated distinct ctx tree
  exact ⟨vrows, hcheck⟩

/-- Memo-graph forward completeness for `VectorizedPlan.checkMemo`. -/
theorem VectorizedPlan.checkMemo_complete_of_memoDerivation
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    (distinct : (vplan.base.singles.map Chip.name ++
      vplan.base.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ())
    (graph : Circuit.MemoDerivation source rom root) :
    ∃ vrows : List (VecPlanRow F),
      vrows.length ≤ graph.rows.card ∧
      vplan.weightedRowCount vrows ≤
        graph.rows.card + (vplan.entries.map fun e => e.lanes - 1).sum ∧
      vplan.checkMemo rom root vrows = .ok () := by
  obtain ⟨wrows, hlen, hbaseCheck⟩ :=
    vplan.base.checkMemo_complete_of_memoDerivation activated distinct ctx graph
  refine ⟨vplan.packWeightedRowsFromBase wrows, ?_, ?_, ?_⟩
  · exact (vplan.packWeightedRowsFromBase_length_le hvalid wrows).trans (le_of_eq hlen)
  · simpa only [hlen] using vplan.packWeightedRowsFromBase_weightedRowCount_le hvalid hbaseCheck
  · exact (vplan.packWeightedRows_complete hvalid hbaseCheck).1

/-- Exact equivalence between `VectorizedPlan.checkMemo` acceptance and `Circuit.MemoDerives`. -/
theorem VectorizedPlan.checkMemo_iff_memoDerives
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation)
    (distinct : (vplan.base.singles.map Chip.name ++
      vplan.base.groups.map (·.checked.layout.name)).Nodup)
    {rom : WireROM F} {root : Message F}
    (ctx : source.checkContext rom root = .ok ()) :
    (∃ vrows : List (VecPlanRow F), vplan.checkMemo rom root vrows = .ok ()) ↔
      Circuit.MemoDerives source rom root := by
  constructor
  · rintro ⟨vrows, hcheck⟩
    obtain ⟨graph, _⟩ := vplan.base.checkMemo_graph activated (vplan.checkMemo_sound hvalid hcheck)
    exact ⟨graph⟩
  · rintro ⟨graph⟩
    obtain ⟨vrows, _, _, hcheck⟩ :=
      vplan.checkMemo_complete_of_memoDerivation hvalid activated distinct ctx graph
    exact ⟨vrows, hcheck⟩

end Aiur.Optimized.Vectorize

/-! ## 4. Axiom Pins -/

/-- info: 'Aiur.Optimized.Grouping.Plan.inspectRow_of_activatedLocalRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.inspectRow_of_activatedLocalRule

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_complete

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_complete_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_complete_unit

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_complete_derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_complete_derives

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_iff_memoDerives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_iff_memoDerives

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.checkMemo_complete_of_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Vectorize.VectorizedPlan.checkMemo_complete_of_derivation

/-- info: 'Aiur.Optimized.Vectorize.VectorizedPlan.checkMemo_iff_memoDerives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Vectorize.VectorizedPlan.checkMemo_iff_memoDerives

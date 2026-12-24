import Aiur.Optimized.Depth.ForwardCompleteness
import Aiur.Tiling.Grouped

/-!
# Forward Completeness Through `Grouping.Plan.checkMemo` & `ExclCtx` (`S7-03`, Link 2)

Constructs valid `WeightedRow` witnesses accepted by `Grouping.Plan.checkMemo` from
any finite derivation `Derivation source rom root` (or `Grouping.Plan.Derives` /
`Grouping.Plan.ActivatedDerives`), lifting grouped rows through `Checked.localRule_iff`
(which exercises `ExclCtx.ofConstraints` / `Member.CompactedSlotCheck` for `C2`-compacted
slots) and `Layout.rowRule_iff`, and single rows through `Activation.activeRule_iff`.

Composes directly with:
1. `Optimized.Depth.Completeness` (`Depth.plan_checkMemo_complete_structural` &
   `Depth.plan_checkMemo_complete`), and
2. Square 6's `ExactEvalFn` → `Physical.Prepared` completeness
   (`GenericArtifact.depth_grouped_checkMemo_complete_exact` &
   `ModulesArtifact.depth_grouped_checkMemo_complete_exact`).
-/

namespace Aiur.Optimized.Grouping

open Circuit
open Aiur.Tiling.Grouped (circuitNames)

variable {F : Type} [Field F] [DecidableEq F]

/-! ## 1. Single-Row & Grouped-Row Lifting Through `ExclCtx` into `Plan.inspectRow` -/

/-- Any `Layout.RowRule` on a certified packed group `p` (obtained through
`p.checked.localRule_iff`, which handles both uncompacted and `ExclCtx`-compacted slots)
passes `p.checked.layout.inspectRow` with `.ok (some (root, premises))`. -/
theorem Layout.inspectRow_of_rowRule {id : String → Except String Nat}
    (p : Packed F id) {rom : WireROM F} {root : Message F} {premises : List (Message F)}
    (hrule : p.checked.layout.RowRule rom root premises) :
    ∃ row : Row F, row.chip = p.checked.layout.name ∧
      p.checked.layout.inspectRow rom row = .ok (some (root, premises)) := by
  set g := p.checked.layout
  obtain ⟨row, m, hchip, hlen, hm, hvalid, hsel, hroot, hprem⟩ := hrule
  refine ⟨row, hchip, ?_⟩
  unfold Layout.inspectRow
  have hshape : row.values.length = g.width ∧ Satisfies g.constraints row.assignment :=
    ⟨hlen, hvalid.1⟩
  have hactNe0 : g.activation.denote row.assignment ≠ 0 := by
    rw [hvalid.2.1]; exact one_ne_zero
  simp only [hshape, and_self, ↓reduceIte, hactNe0]
  cases hf : g.members.find? (fun n => decide (row.assignment n.selector = 1)) with
  | none =>
      have hno := List.find?_eq_none.mp hf m hm
      simp [hsel] at hno
  | some n =>
      have hn : n ∈ g.members := List.mem_of_find?_eq_some hf
      have hselN : row.assignment n.selector = 1 := by simpa using List.find?_some hf
      obtain ⟨m0, _, _, huniqSel⟩ :=
        g.select p.checked.certificate.shapes row.assignment hvalid.1 hvalid.2.1
      have hmEq : m0.selector = m.selector := by
        have h1 := huniqSel m hm
        rw [hsel] at h1
        unfold selected at h1
        split_ifs at h1 with heq
        · exact Option.some.inj heq
        · exact absurd h1 one_ne_zero
      have hnEq : m0.selector = n.selector := by
        have h1 := huniqSel n hn
        rw [hselN] at h1
        unfold selected at h1
        split_ifs at h1 with heq
        · exact Option.some.inj heq
        · exact absurd h1 one_ne_zero
      have hnm : n = m := p.checked.certificate.unique n hn m hm (hnEq.symm.trans hmEq)
      subst hnm
      simp only [hvalid, ↓reduceIte, hroot, hprem]

/-- Lift any `Plan.LocalRule` (single chip or `ExclCtx`-compacted grouped chip) into
an active physical row accepted by `plan.inspectRow`. -/
theorem Plan.inspectRow_of_localRule {source : Circuit.System F} {id : String → Except String Nat}
    (plan : Plan source id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {rom : WireROM F} {root : Message F} {premises : List (Message F)}
    (hrule : plan.LocalRule rom root premises) :
    ∃ row : Row F, plan.inspectRow rom row = .ok (some (root, premises)) := by
  obtain ⟨hndSingles, hndGroups, hdisj⟩ := List.nodup_append.mp names
  rcases hrule with ⟨c, hc, hcRule⟩ | ⟨p, hp, hpRule⟩
  · have hwf := activated c hc
    obtain ⟨row, hchip, hvalid, hsel, hrecv, hprem⟩ :=
      (Activation.activeRule_iff c hwf.1 hwf.2 rom root premises).mpr hcRule
    refine ⟨row, ?_⟩
    unfold Plan.inspectRow
    have hfind : plan.singles.find? (·.name == row.chip) = some c := by
      rw [hchip]
      cases hf : plan.singles.find? (·.name == c.name) with
      | none => exact absurd (List.find?_eq_none.mp hf c hc) (by simp)
      | some c' =>
          have hc' := List.mem_of_find?_eq_some hf
          have hnm : c'.name = c.name := by simpa using List.find?_some hf
          rw [List.inj_on_of_nodup_map hndSingles hc' hc hnm]
    have hchk : (Activation.compile c).checkRow rom row = .ok (root, premises) := by
      apply Chip.checkRow_iff.mpr
      exact ⟨hvalid, Prod.ext hrecv.symm hprem.symm⟩
    simp only [hfind, hchk, hsel, ↓reduceIte]
  · obtain ⟨row, hchip, hinsp⟩ := Layout.inspectRow_of_rowRule p hpRule
    refine ⟨row, ?_⟩
    unfold Plan.inspectRow
    have hnoSingle : plan.singles.find? (·.name == row.chip) = none := by
      rw [hchip]
      apply List.find?_eq_none.mpr
      intro c hc hsame
      exact hdisj c.name (List.mem_map.mpr ⟨c, hc, rfl⟩) p.checked.layout.name
        (List.mem_map.mpr ⟨p, hp, rfl⟩) (beq_iff_eq.mp hsame)
    have hfindGroup : plan.groups.find? (·.checked.layout.name == row.chip) = some p := by
      rw [hchip]
      cases hf : plan.groups.find? (·.checked.layout.name == p.checked.layout.name) with
      | none => exact absurd (List.find?_eq_none.mp hf p hp) (by simp)
      | some q =>
          have hq := List.mem_of_find?_eq_some hf
          have hnm : q.checked.layout.name = p.checked.layout.name := by
            simpa using List.find?_some hf
          rw [List.inj_on_of_nodup_map hndGroups hq hp hnm]
    simp only [hnoSingle, hfindGroup, hinsp]

/-- Lift any source `RuleInstance.node` into an active physical row accepted by
`plan.inspectRow`. -/
theorem Plan.inspectRow_of_chip_localRule {source : Circuit.System F}
    {id : String → Except String Nat}
    (plan : Plan source id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {rom : WireROM F} {c : Chip F} (hfound : source.findChip? c.name = some c)
    {root : Message F} {premises : List (Message F)}
    (hrule : c.LocalRule rom root premises) :
    ∃ row : Row F, plan.inspectRow rom row = .ok (some (root, premises)) :=
  plan.inspectRow_of_localRule activated names
    ((plan.localRule_iff rom root premises).mpr ⟨c, hfound, hrule⟩)

/-! ## 2. Whole-Derivation Forward Completeness Into `Grouping.Plan.checkMemo` -/

private def collectRuleInstances {sys : Circuit.System F} {rom : WireROM F} :
    {m : Message F} → Derivation sys rom m → List (RuleInstance sys rom)
  | _, .node chip row lookup valid children =>
      .node chip row lookup valid :: collectForestInstances children
  | _, .table _ => []
where
  collectForestInstances {ms : List (Message F)} :
      Derivations sys rom ms → List (RuleInstance sys rom)
    | .nil => []
    | .cons hd tl => collectRuleInstances hd ++ collectForestInstances tl

private theorem collectRuleInstances_length {sys : Circuit.System F} {rom : WireROM F}
    {m : Message F} (t : Derivation sys rom m) :
    (collectRuleInstances t).length = t.rows.length := by
  induction t using Derivation.rec
    (motive_2 := fun ms ts => (collectRuleInstances.collectForestInstances ts).length = ts.rows.length) with
  | node _ _ _ _ _ ih => simp [collectRuleInstances, Derivation.rows, ih]
  | table _ => rfl
  | nil => rfl
  | cons _ _ ih1 ih2 =>
      simp [collectRuleInstances.collectForestInstances, Derivations.rows, ih1, ih2]

private theorem collectRuleInstances_closed {sys : Circuit.System F} {rom : WireROM F}
    {m : Message F} (t : Derivation sys rom m) :
    (∀ r ∈ collectRuleInstances t, r.isNode = true) ∧
    (¬ sys.MapClaim m → ∃ r ∈ collectRuleInstances t, r.conclusion = m) ∧
    (∀ r ∈ collectRuleInstances t, ∀ q ∈ r.premises, ¬ sys.MapClaim q →
      ∃ r' ∈ collectRuleInstances t, r'.conclusion = q) := by
  induction t using Derivation.rec
    (motive_2 := fun ms ts =>
      (∀ r ∈ collectRuleInstances.collectForestInstances ts, r.isNode = true) ∧
      (∀ q ∈ ms, ¬ sys.MapClaim q →
        ∃ r ∈ collectRuleInstances.collectForestInstances ts, r.conclusion = q) ∧
      (∀ r ∈ collectRuleInstances.collectForestInstances ts, ∀ q ∈ r.premises, ¬ sys.MapClaim q →
        ∃ r' ∈ collectRuleInstances.collectForestInstances ts, r'.conclusion = q)) with
  | table member =>
      exact ⟨fun _ h => (by cases h), fun h => absurd member h, fun _ h _ _ _ => (by cases h)⟩
  | node chip row lookup valid children ih =>
      refine ⟨?_, fun _ => ⟨.node chip row lookup valid, List.mem_cons_self, rfl⟩, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrT
        · rfl
        · exact ih.1 r hrT
      · intro r hr q hq hns
        rcases List.mem_cons.mp hr with rfl | hrT
        · obtain ⟨r', hr', hc⟩ := ih.2.1 q hq hns
          exact ⟨r', List.mem_cons_of_mem _ hr', hc⟩
        · obtain ⟨r', hr', hc⟩ := ih.2.2 r hrT q hq hns
          exact ⟨r', List.mem_cons_of_mem _ hr', hc⟩
  | nil =>
      exact ⟨fun _ h => (by cases h), fun _ h _ => (by cases h), fun _ h _ _ _ => (by cases h)⟩
  | cons _ _ ih1 ih2 =>
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact ih1.1 r h1
        · exact ih2.1 r h2
      · intro q hq hns
        rcases List.mem_cons.mp hq with rfl | hqT
        · obtain ⟨r, hr, hc⟩ := ih1.2.1 hns
          exact ⟨r, List.mem_append_left _ hr, hc⟩
        · obtain ⟨r, hr, hc⟩ := ih2.2.1 q hqT hns
          exact ⟨r, List.mem_append_right _ hr, hc⟩
      · intro r hr q hq hns
        rcases List.mem_append.mp hr with h1 | h2
        · obtain ⟨r', hr', hc⟩ := ih1.2.2 r h1 q hq hns
          exact ⟨r', List.mem_append_left _ hr', hc⟩
        · obtain ⟨r', hr', hc⟩ := ih2.2.2 r h2 q hq hns
          exact ⟨r', List.mem_append_right _ hr', hc⟩

/-- **Headline Forward Completeness for `Grouping.Plan.checkMemo` (`S7-03`, Link 2):**
From any finite derivation `tree : Derivation source rom root`, constructs active physical
weighted rows `wrows` (through `Activation.activeRule_iff`, `Checked.localRule_iff` /
`ExclCtx`, and `Layout.rowRule_iff`) satisfying:
1. `wrows.length = tree.rows.length` (exact logical row count preservation),
2. `∀ w ∈ wrows, 0 ≤ w.multiplicity` (non-negative provide weights),
3. `∀ w ∈ wrows, ∃ cl, plan.inspectRow rom w.row = .ok (some cl)` (every row active), and
4. `plan.checkMemo rom root wrows = .ok ()`. -/
theorem Plan.checkMemo_complete_of_derivation_exact {source : Circuit.System F}
    {id : String → Except String Nat}
    (plan : Plan source id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {rom : WireROM F} {root : Message F}
    (hctx : source.checkContext rom root = .ok ())
    (tree : Derivation source rom root) :
    ∃ wrows : List (WeightedRow F),
      wrows.length = tree.rows.length ∧
      (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
      plan.checkMemo rom root wrows = .ok () := by
  let rules := collectRuleInstances tree
  have hclosed := collectRuleInstances_closed tree
  -- Lift each node rule instance to a physical `Row F` passing `plan.inspectRow`
  have hliftAll : ∀ (rs : List (RuleInstance source rom)),
      (∀ r ∈ rs, r.isNode = true) →
      ∃ rows : List (Row F),
        rows.length = rs.length ∧
        List.Forall₂ (fun row r => plan.inspectRow rom row = .ok (some r.claims)) rows rs := by
    intro rs
    induction rs with
    | nil => intro _; exact ⟨[], rfl, List.Forall₂.nil⟩
    | cons r rest ih =>
        intro hnodes
        have hrNode := hnodes r List.mem_cons_self
        obtain ⟨rows', hlen', hrel'⟩ := ih (fun x hx => hnodes x (List.mem_cons_of_mem _ hx))
        cases r with
        | table _ _ => simp [RuleInstance.isNode] at hrNode
        | node chip row lookup valid =>
            have hname := System.findChip_name lookup
            have hfound : source.findChip? chip.name = some chip := by rw [hname]; exact lookup
            have hlocal : chip.LocalRule rom (chip.receive row) (chip.premises row) :=
              ⟨row, hname.symm, valid, rfl, rfl⟩
            obtain ⟨physRow, hinsp⟩ :=
              plan.inspectRow_of_chip_localRule activated names hfound hlocal
            exact ⟨physRow :: rows', by simp [hlen'], List.Forall₂.cons hinsp hrel'⟩
  obtain ⟨physRows, hphysLen, hphysRel⟩ := hliftAll rules hclosed.1
  let claims := rules.map RuleInstance.claims
  let static : Message F → Bool := fun c => decide (source.MapClaim c)
  let demands := Balance.required static root claims
  have hcovered : ∀ claim ∈ demands, ∃ cl ∈ claims, cl.1 = claim := by
    intro claim hclaim
    obtain ⟨hused, hns⟩ := List.mem_filter.mp hclaim
    have hns' : ¬ source.MapClaim claim := by simpa [static] using hns
    have hex : ∃ r ∈ rules, r.conclusion = claim := by
      rcases List.mem_cons.mp hused with rfl | hprem
      · exact hclosed.2.1 hns'
      · obtain ⟨cl, hcl, hq⟩ := List.mem_flatMap.mp hprem
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcl
        exact hclosed.2.2 r hr claim hq hns'
    obtain ⟨r, hr, hc⟩ := hex
    exact ⟨r.claims, List.mem_map.mpr ⟨r, hr, rfl⟩, hc⟩
  -- Pair `physRows` with `Balance.weigh demands claims`
  have hweighPlan : ∀ (rows : List (Row F)) (rs : List (RuleInstance source rom)) (ds : List (Message F)),
      List.Forall₂ (fun row r => plan.inspectRow rom row = .ok (some r.claims)) rows rs →
      ∃ wrs : List (WeightedRow F),
        wrs.length = rows.length ∧
        (∀ w ∈ wrs, 0 ≤ w.multiplicity) ∧
        wrs.mapM (plan.weigh rom) = .ok ((Balance.weigh ds (rs.map RuleInstance.claims)).map some) := by
    intro rows rs ds hrel
    induction hrel generalizing ds with
    | nil => exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
    | @cons row r rows' rs' hhead _ ih =>
        obtain ⟨wrs', hlen', hnn', hmap'⟩ := ih (ds.filter fun c => decide (c ≠ r.claims.1))
        refine ⟨⟨row, Accumulator.value (Accumulator.requires ds) r.claims.1⟩ :: wrs', by simp [hlen'], ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · simp only [Accumulator.value_requires]
            exact Int.natCast_nonneg _
          · exact hnn' w hw'
        · apply mapM_ok_iff.mpr
          simp only [List.map_cons, Balance.weigh]
          apply List.Forall₂.cons
          · simp [Plan.weigh, hhead]
          · exact mapM_ok_iff.mp hmap'
  obtain ⟨wrows, hwLen, hnn, hmapped⟩ := hweighPlan physRows rules demands hphysRel
  have hactOut : activeRules ((Balance.weigh demands claims).map some) = Balance.weigh demands claims := by
    simp [activeRules, List.filterMap_map]
  have hzero := Balance.weigh_balanced (static := static) (root := root) hcovered
  refine ⟨wrows, ?_, hnn, ?_⟩
  · rw [hwLen, hphysLen]
    exact collectRuleInstances_length tree
  · unfold Plan.checkMemo
    simp only [hctx, hmapped, bind, Except.bind, pure, Except.pure]
    change (if (Balance.accumulator (fun c => decide (source.MapClaim c)) root
        (activeRules ((Balance.weigh demands claims).map some))).isZero then
        (Except.ok () : Except String Unit) else _) = Except.ok ()
    rw [hactOut]
    rw [if_pos (show (Balance.accumulator (fun c => decide (source.MapClaim c)) root
      (Balance.weigh demands claims)).isZero = true from hzero)]

/-- Existential forward completeness from `Grouping.Plan.Derives` into `Grouping.Plan.checkMemo`. -/
theorem Plan.checkMemo_complete_of_derives {source : Circuit.System F}
    {id : String → Except String Nat}
    (plan : Plan source id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {rom : WireROM F} {root : Message F}
    (hctx : source.checkContext rom root = .ok ())
    (derived : plan.Derives rom root) :
    ∃ wrows : List (WeightedRow F),
      (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
      plan.checkMemo rom root wrows = .ok () := by
  obtain ⟨tree⟩ := plan.derives_sound derived
  obtain ⟨wrows, _, hnn, hchk⟩ := plan.checkMemo_complete_of_derivation_exact activated names hctx tree
  exact ⟨wrows, hnn, hchk⟩

end Aiur.Optimized.Grouping

/-! ## 3. Composed Depth + Grouping `Plan.checkMemo` Forward Completeness -/

namespace Aiur.Optimized.Depth

open Circuit
open Aiur.Tiling.Grouped (circuitNames)

variable {F : Type} [Field F] [DecidableEq F]

/-- **Composed Depth + Grouping `Plan.checkMemo` Forward Completeness (`S7-03`):**
Given a physical derivation `tree : Derivation source rom root` with `tree.height ≤ 2 ^ cfg.bits`,
lifts it through `Depth.system cfg source` (under `Depth.Structural.Facts` and `Depth.ExactHonest`)
and through any certified `Grouping.Plan (Depth.system cfg source) id`, producing active
non-negative weighted rows `wrows` with `wrows.length = tree.rows.length` accepted by
`plan.checkMemo rom (liftMsg cfg root d) wrows = .ok ()`. -/
theorem plan_checkMemo_complete_structural {cfg : Config} {source : System F}
    {id : String → Except String Nat} {rom : WireROM F}
    (wf : source.WellFormed) (facts : Structural.Facts cfg source) (honest : ExactHonest cfg source)
    (plan : Grouping.Plan (system cfg source) id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {root : Message F} (hrootWf : root.WellFormed source.enums)
    (hrootPub : root.PublicArguments source.enums) (hromValid : rom.Valid)
    (tree : Derivation source rom root) (hheight : tree.height ≤ 2 ^ cfg.bits) :
    ∃ d : Nat, d ≤ tree.height ∧
      ∃ wrows : List (WeightedRow F),
        wrows.length = tree.rows.length ∧
        (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
        plan.checkMemo rom (liftMsg cfg root d) wrows = .ok () := by
  obtain ⟨d, hdLe, tree', hrowsEq, _⟩ :=
    derivation_complete_structural facts honest tree hheight
  have hctx : (system cfg source).checkContext rom (liftMsg cfg root d) = .ok () :=
    System.checkContext_iff.mpr
      ⟨liftMsg_wellFormed cfg source.enums d hrootWf,
       liftMsg_publicArguments cfg source.enums d hrootPub,
       hromValid,
       system_wellFormed wf facts⟩
  obtain ⟨wrows, hwLen, hnn, hchk⟩ :=
    plan.checkMemo_complete_of_derivation_exact activated names hctx tree'
  exact ⟨d, hdLe, wrows, hwLen.trans hrowsEq, hnn, hchk⟩

/-- Specialization of `plan_checkMemo_complete_structural` to `Depth.Certified cfg source`. -/
theorem plan_checkMemo_complete {cfg : Config} {source : System F}
    {id : String → Except String Nat} {rom : WireROM F}
    (wf : source.WellFormed) (certified : Certified cfg source)
    (noExempt : ∀ name ∈ cfg.structural, cfg.recursive name = false)
    (honest : ExactHonest cfg source)
    (plan : Grouping.Plan (system cfg source) id) (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {root : Message F} (hrootWf : root.WellFormed source.enums)
    (hrootPub : root.PublicArguments source.enums) (hromValid : rom.Valid)
    (tree : Derivation source rom root) (hheight : tree.height ≤ 2 ^ cfg.bits) :
    ∃ d : Nat, d ≤ tree.height ∧
      ∃ wrows : List (WeightedRow F),
        wrows.length = tree.rows.length ∧
        (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
        plan.checkMemo rom (liftMsg cfg root d) wrows = .ok () :=
  plan_checkMemo_complete_structural wf (certified.facts.toStructural noExempt) honest plan
    activated names hrootWf hrootPub hromValid tree hheight

end Aiur.Optimized.Depth

/-! ## 4. Square 6 → Depth → Grouping `Plan.checkMemo` End-to-End Forward Completeness -/

namespace Aiur.Optimized

open Circuit
open Aiur.Tiling.Grouped (circuitNames)

variable {F : Type} [Field F] [DecidableEq F]

/-- **End-to-End `GenericArtifact` → `Physical.Prepared` → `Depth` → `Grouping.Plan.checkMemo`
Forward Completeness (`S7-03`):**
Under an explicit derivation-height budget (`≤ 2 ^ cfg.bits`) and logical-row budget (`≤ N`)
on the physical derivation produced by Square 6's `ptrEqFree`-free completeness, constructs
a depth-lifted root `root'` (`Depth.erase cfg root' = Erasure.message ...`, `root'.channel ∉ cfg.names`)
and weighted rows `wrows` (`wrows.length ≤ N`, non-negative multiplicities) accepted by
`plan.checkMemo (Erasure.rawROM wrom) root' wrows = .ok ()`, preserving `wrom.Valid`,
`Erasure.Signed`, `HeapCells`, and `Represents`. -/
theorem GenericArtifact.depth_grouped_checkMemo_complete_exact
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (facts : Depth.Structural.Facts cfg physical.system)
    (honest : Depth.ExactHonest cfg physical.system)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {N : Nat}
    (hbudget :
      let wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
      ∀ {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.system.enums wires (entryValues args) →
        output.decode compiled.system.enums = some (value.mapAddress encode) →
        Erasure.Signed compiled.system ⟨name, wires, output⟩ →
        Derives physical.system (Erasure.rawROM wrom)
          (Erasure.message compiled.system ⟨name, wires, output⟩) →
        ∃ tree : Derivation physical.system (Erasure.rawROM wrom)
            (Erasure.message compiled.system ⟨name, wires, output⟩),
          tree.height ≤ 2 ^ cfg.bits ∧ tree.rows.length ≤ N) :
    let wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
    let decodedRom := ((ROM.ofHeap heap encode).encode specialized.program.enums).decode
      specialized.program.enums
    ∃ wires output root' wrows,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      wrom.Valid ∧
      Erasure.Signed compiled.system ⟨name, wires, output⟩ ∧
      Depth.erase cfg root' = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      root'.channel ∉ cfg.names ∧
      wrows.length ≤ N ∧
      (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
      plan.checkMemo (Erasure.rawROM wrom) root' wrows = .ok () ∧
      HeapCells decodedRom encode heap ∧
      Represents decodedRom heap value (value.mapAddress encode) := by
  obtain ⟨wires, output, hargs, hdec, hwromValid, hsigned, hphysDer, hcells, hrep⟩ :=
    compiled.physical_heap_complete_exact physical selected evaluated encode distinct
  obtain ⟨original, hfound⟩ := Option.isSome_iff_exists.mp (compiled.valid.entry_chip selected)
  have hfoundName : compiled.system.findChip? (⟨name, wires, output⟩ : Message F).channel = some original :=
    hfound
  set wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
  set msg := Erasure.message compiled.system ⟨name, wires, output⟩
  have hmsgWf : msg.WellFormed physical.system.enums :=
    Erasure.message_wellFormed_of_findChip compiled.system physical.system.enums hfoundName
  have hmsgPub : msg.PublicArguments physical.system.enums :=
    Erasure.message_publicArguments_of_findChip compiled.system physical.system.enums hfoundName
  have hmsgCh : msg.channel = name := by
    have hdyn : Erasure.dynamic compiled.system name = true := by
      simp [Erasure.dynamic, hfoundName]
    simp [msg, Erasure.message, hdyn, Erasure.flatten]
  have houtside : name ∉ cfg.names := by
    have hmemE : Erasure.chip compiled.system original ∈ (Erasure.system compiled.system).chips :=
      List.mem_map.mpr ⟨original, List.mem_of_find?_eq_some hfound, rfl⟩
    have hchE : (Erasure.chip compiled.system original).name = name := by
      simpa [Erasure.chip] using System.findChip_name hfound
    have hEntry : name ∈ compiled.artifact.entries := by
      simpa only [compiled.valid.entries_eq] using selected
    have hrepEq : Dedup.rename physical.merged.representatives name = name :=
      physical.merged.certificate.2.2.2.2.2.2.2.2 name hEntry
    have hfoundP := physical.merged.certificate.2.1 (Erasure.chip compiled.system original) hmemE
    rw [hchE, hrepEq] at hfoundP
    have hpName := System.findChip_name hfoundP
    rw [← hpName]
    exact facts.chipName _ (List.mem_of_find?_eq_some hfoundP)
  obtain ⟨tree, hheight, hrowsLe⟩ := hbudget hargs hdec hsigned hphysDer
  obtain ⟨d, _, wrows, hwLen, hnn, hchk⟩ :=
    Depth.plan_checkMemo_complete_structural physical.system_wellFormed facts honest plan
      activated names hmsgWf hmsgPub (Erasure.rawROM_valid hwromValid) tree hheight
  refine ⟨wires, output, Depth.liftMsg cfg msg d, wrows, hargs, hdec, hwromValid, hsigned,
    Depth.erase_liftMsg cfg msg d, ?_, hwLen.symm ▸ hrowsLe, hnn, hchk, hcells, hrep⟩
  rw [Depth.liftMsg_channel, hmsgCh]
  exact houtside

/-- **End-to-End `ModulesArtifact` → `Physical.Prepared` → `Depth` → `Grouping.Plan.checkMemo`
Forward Completeness (`S7-03`):**
Module-level counterpart of `GenericArtifact.depth_grouped_checkMemo_complete_exact`. -/
theorem ModulesArtifact.depth_grouped_checkMemo_complete_exact
    {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (facts : Depth.Structural.Facts cfg physical.system)
    (honest : Depth.ExactHonest cfg physical.system)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    {external : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn external args value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {N : Nat}
    (hbudget :
      let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
      ∀ {entry} (_ : prepared.find? external = some entry)
        {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires (entryValues args) →
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) →
        Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        Derives physical.system (Erasure.rawROM wrom)
          (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ tree : Derivation physical.system (Erasure.rawROM wrom)
            (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          tree.height ≤ 2 ^ cfg.bits ∧ tree.rows.length ≤ N) :
    let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
    let decodedRom := ((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
      compiled.specialized.program.enums
    ∃ entry, prepared.find? external = some entry ∧
      ∃ wires output root' wrows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        wrom.Valid ∧
        Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase cfg root' =
          Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        root'.channel ∉ cfg.names ∧
        wrows.length ≤ N ∧
        (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
        plan.checkMemo (Erasure.rawROM wrom) root' wrows = .ok () ∧
        HeapCells decodedRom encode heap ∧
        Represents decodedRom heap value (value.mapAddress encode) := by
  obtain ⟨entry, hfind, heval⟩ := evaluated
  exact ⟨entry, hfind,
    compiled.circuit.depth_grouped_checkMemo_complete_exact physical facts honest plan activated
      names (Modules.Prepared.entry_mem hfind) heval encode distinct (hbudget hfind)⟩

end Aiur.Optimized

/-! ## 5. Axiom Pins -/

section GroupingMemoCompletenessAxioms

/-- info: 'Aiur.Optimized.Grouping.Layout.inspectRow_of_rowRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Layout.inspectRow_of_rowRule

/-- info: 'Aiur.Optimized.Grouping.Plan.inspectRow_of_localRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.inspectRow_of_localRule

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_complete_of_derivation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_complete_of_derivation_exact

/-- info: 'Aiur.Optimized.Grouping.Plan.checkMemo_complete_of_derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Grouping.Plan.checkMemo_complete_of_derives

/-- info: 'Aiur.Optimized.Depth.plan_checkMemo_complete_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.plan_checkMemo_complete_structural

/-- info: 'Aiur.Optimized.Depth.plan_checkMemo_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.plan_checkMemo_complete

/-- info: 'Aiur.Optimized.GenericArtifact.depth_grouped_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.GenericArtifact.depth_grouped_checkMemo_complete_exact

/-- info: 'Aiur.Optimized.ModulesArtifact.depth_grouped_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.ModulesArtifact.depth_grouped_checkMemo_complete_exact

end GroupingMemoCompletenessAxioms


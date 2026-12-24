import Aiur.Optimized.Depth.Grouped
import Aiur.Optimized.ExactCompleteness

/-!
# Forward Completeness Through the Depth Pass (`S7-03`, Link 1)

Lifts any closed finite derivation `tree : Derivation source rom root` in a physical
circuit system `source` into a closed finite derivation over `Depth.system cfg source`
under explicit derivation-height budget (`tree.height ≤ 2 ^ cfg.bits`) and honest
`.exact`-slot exclusivity (`Depth.ExactHonest`), covering both `Depth.Certified` and
`Depth.Structural.certify` (including exempt SCCs).

Key guarantees:
1. `Depth.compileChip_wellFormed` & `Depth.system_wellFormed`: `Depth.system cfg source`
   preserves `System.WellFormed`.
2. `Depth.rangeMessage_mapClaim`: every limb value `n < 2 ^ width` for `width ∈ cfg.limbs`
   is a static `MapClaim` of `Depth.system cfg source`.
3. `Depth.derivation_complete_structural` & `Depth.derivation_complete`: constructs an
   explicit `tree' : Derivation (Depth.system cfg source) rom (liftMsg cfg root d)` with
   `Depth.erase cfg (liftMsg cfg root d) = root`, `tree'.rows.length = tree.rows.length`,
   and `tree'.height = tree.height` (every added range check is a static table leaf).
4. `Depth.checkMemo_complete_structural`: constructs weighted rows `wrows` with
   `wrows.length ≤ tree.rows.length` accepted by
   `(Depth.system cfg source).checkMemo rom root' wrows = .ok ()`.
-/

namespace Aiur.Optimized.Depth

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

/-! ## 0. Transport Helpers for `Derivation` / `Derivations` -/

private def castDeriv {sys : System F} {rom : WireROM F} {m₁ m₂ : Message F}
    (h : m₁ = m₂) (t : Derivation sys rom m₁) : Derivation sys rom m₂ :=
  h ▸ t

private theorem castDeriv_rows {sys : System F} {rom : WireROM F} {m₁ m₂ : Message F}
    (h : m₁ = m₂) (t : Derivation sys rom m₁) :
    (castDeriv h t).rows = t.rows := by
  subst h; rfl

private theorem castDeriv_height {sys : System F} {rom : WireROM F} {m₁ m₂ : Message F}
    (h : m₁ = m₂) (t : Derivation sys rom m₁) :
    (castDeriv h t).height = t.height := by
  subst h; rfl

private def castDerivs {sys : System F} {rom : WireROM F} {ms₁ ms₂ : List (Message F)}
    (h : ms₁ = ms₂) (ts : Derivations sys rom ms₁) : Derivations sys rom ms₂ :=
  h ▸ ts

private theorem castDerivs_rows {sys : System F} {rom : WireROM F} {ms₁ ms₂ : List (Message F)}
    (h : ms₁ = ms₂) (ts : Derivations sys rom ms₁) :
    (castDerivs h ts).rows = ts.rows := by
  subst h; rfl

private theorem castDerivs_height {sys : System F} {rom : WireROM F} {ms₁ ms₂ : List (Message F)}
    (h : ms₁ = ms₂) (ts : Derivations sys rom ms₁) :
    (castDerivs h ts).height = ts.height := by
  subst h; rfl

/-! ## 1. `Depth.Facts` → `Structural.Facts` and Well-Formedness Preservation -/

/-- Every pure `Depth.Facts` certificate is a `Structural.Facts` certificate (with no exempt SCCs). -/
theorem Facts.toStructural {cfg : Config} {source : System F}
    (facts : Facts cfg source) (noExempt : ∀ name ∈ cfg.structural, cfg.recursive name = false) :
    Structural.Facts cfg source where
  tables := {
    nodup := facts.nodup
    chipName := fun _ h => by cases h
    sendName := fun _ h => by cases h
    mapName := facts.mapName
    mapInput := facts.mapInput
    mapOutput := facts.mapOutput
    mapPlain := facts.mapPlain
    tableName := facts.tableName
    formed := fun _ h => by cases h
    length := fun _ h => by cases h
    slot := fun _ h => by cases h }
  chipName := facts.chipName
  sendName := facts.sendName
  formed := facts.formed
  length := facts.length
  slot := fun chip hchip pair hpair => by
    unfold Structural.slotOK
    rw [facts.slot chip hchip pair hpair]
    rfl
  exempt := noExempt

private theorem arithExpr_inBounds_mono {n m : Nat} (hle : n ≤ m) :
    ∀ {e : ArithExpr F}, e.inBounds n = true → e.inBounds m = true
  | .const _, _ => rfl
  | .var v, hv => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hv ⊢
      exact Nat.lt_of_lt_of_le hv hle
  | .add a b, hab => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab ⊢
      exact ⟨arithExpr_inBounds_mono hle hab.1, arithExpr_inBounds_mono hle hab.2⟩
  | .sub a b, hab => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab ⊢
      exact ⟨arithExpr_inBounds_mono hle hab.1, arithExpr_inBounds_mono hle hab.2⟩
  | .mul a b, hab => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hab ⊢
      exact ⟨arithExpr_inBounds_mono hle hab.1, arithExpr_inBounds_mono hle hab.2⟩

private theorem send_inBounds_mono {n m : Nat} (hle : n ≤ m) {s : Send F}
    (hs : s.inBounds n = true) : s.inBounds m = true := by
  simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs ⊢
  exact ⟨⟨fun v hv => Nat.lt_of_lt_of_le (hs.1.1 v hv) hle,
    arithExpr_inBounds_mono hle hs.1.2⟩,
    fun e he => arithExpr_inBounds_mono hle (hs.2 e he)⟩

private theorem memoryLookup_inBounds_mono {n m : Nat} (hle : n ≤ m) {l : MemoryLookup F}
    (hl : l.inBounds n = true) : l.inBounds m = true := by
  simp only [MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hl ⊢
  exact ⟨⟨arithExpr_inBounds_mono hle hl.1.1, arithExpr_inBounds_mono hle hl.1.2⟩,
    fun e he => arithExpr_inBounds_mono hle (hl.2 e he)⟩

theorem nextColumn_le (limbs : List Nat) :
    ∀ (col : Nat) (pairs : List (Send F × SlotKind)),
      col ≤ nextColumn limbs col pairs
  | _, [] => le_rfl
  | col, (_, kind) :: rest =>
      Nat.le_trans (Nat.le_add_right col (kind.width limbs))
        (nextColumn_le limbs (col + kind.width limbs) rest)

private theorem gapExpr_inBounds :
    ∀ (limbs : List Nat) (col n : Nat), col + limbs.length ≤ n →
      (gapExpr (F := F) limbs col).inBounds n = true
  | [], _, _, _ => rfl
  | _ :: ws, col, n, h => by
      simp only [List.length_cons] at h
      have hlt : col < n := by omega
      simp [gapExpr, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, hlt,
        gapExpr_inBounds ws (col + 1) n (by omega)]

private theorem mainSends_inBounds (limbs : List Nat) (depthCol numVars : Nat)
    (hdepth : depthCol < numVars) :
    ∀ (col : Nat) (pairs : List (Send F × SlotKind)),
      nextColumn limbs col pairs ≤ numVars →
      (∀ p ∈ pairs, p.1.inBounds numVars = true) →
      ∀ s ∈ mainSends limbs (.var depthCol) col pairs, s.inBounds numVars = true
  | _, [], _, _, _, hs => by simp [mainSends] at hs
  | col, (send, kind) :: rest, hnext, hin, s, hs => by
      simp only [mainSends, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hsIn := hin (send, kind) List.mem_cons_self
        have hcolEnd : col + kind.width limbs ≤ numVars :=
          Nat.le_trans (nextColumn_le limbs (col + kind.width limbs) rest) hnext
        cases kind with
        | plain => exact hsIn
        | exact =>
            simp only [Send.extend, extra, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, List.mem_singleton] at hsIn ⊢
            refine ⟨hsIn.1, fun e he => ?_⟩
            rcases he with he | rfl
            · exact hsIn.2 e he
            · simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, hdepth]
        | gap =>
            simp only [Send.extend, extra, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, List.mem_singleton] at hsIn ⊢
            refine ⟨hsIn.1, fun e he => ?_⟩
            rcases he with he | rfl
            · exact hsIn.2 e he
            · simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hdepth, trivial⟩, gapExpr_inBounds limbs col numVars hcolEnd⟩
        | external =>
            simp only [Send.extend, extra, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, List.mem_singleton] at hsIn ⊢
            refine ⟨hsIn.1, fun e he => ?_⟩
            rcases he with he | rfl
            · exact hsIn.2 e he
            · simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq]
              simp only [SlotKind.width] at hcolEnd
              exact Nat.lt_of_succ_le hcolEnd
      · exact mainSends_inBounds limbs depthCol numVars hdepth (col + kind.width limbs) rest hnext
          (fun p hp => hin p (List.mem_cons_of_mem _ hp)) s hs

private theorem limbChecks_inBounds (numVars : Nat) (enable : ArithExpr F)
    (hen : enable.inBounds numVars = true) :
    ∀ (limbs : List Nat) (col : Nat), col + limbs.length ≤ numVars →
      ∀ s ∈ limbChecks limbs col enable, s.inBounds numVars = true
  | [], _, _, _, hs => by simp [limbChecks] at hs
  | _ :: ws, col, h, s, hs => by
      simp only [List.length_cons] at h
      simp only [limbChecks, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hlt : col < numVars := by omega
        simp only [rangeSend, unitWire, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton,
          ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq]
        refine ⟨⟨fun _ hx => by simp at hx, hen⟩, fun e he => ?_⟩
        subst he
        exact decide_eq_true hlt
      · exact limbChecks_inBounds numVars enable hen ws (col + 1) (by omega) s hs

private theorem rangeSends_inBounds (limbs : List Nat) (numVars : Nat) :
    ∀ (col : Nat) (pairs : List (Send F × SlotKind)),
      nextColumn limbs col pairs ≤ numVars →
      (∀ p ∈ pairs, p.1.enable.inBounds numVars = true) →
      ∀ s ∈ rangeSends limbs col pairs, s.inBounds numVars = true
  | _, [], _, _, _, hs => by simp [rangeSends] at hs
  | col, (send, kind) :: rest, hnext, hen, s, hs => by
      simp only [rangeSends, List.mem_append] at hs
      rcases hs with hs | hs
      · split at hs
        · rename_i hgap
          subst hgap
          have hcolEnd : col + limbs.length ≤ numVars :=
            Nat.le_trans (nextColumn_le limbs (col + limbs.length) rest) hnext
          exact limbChecks_inBounds numVars send.enable (hen (send, .gap) List.mem_cons_self)
            limbs col hcolEnd s hs
        · cases hs
      · exact rangeSends_inBounds limbs numVars (col + kind.width limbs) rest hnext
          (fun p hp => hen p (List.mem_cons_of_mem _ hp)) s hs

/-- `compileChip` preserves `Chip.wellFormed` whenever `chip` is well-formed and
every `.exact`/`.gap` slot occurs only on a recursive chip. -/
theorem compileChip_wellFormed (limbs : List Nat) (plan : ChipPlan) (chip : Chip F)
    (formed : chip.wellFormed = true)
    (hdepthUse : ∀ pair ∈ chip.sends.zip plan.slots,
      (pair.2 = .exact ∨ pair.2 = .gap) → plan.recursive = true) :
    (compileChip limbs plan chip).wellFormed = true := by
  set pairs := chip.sends.zip plan.slots
  set nVars := nextColumn limbs (plan.base chip) pairs
  have hbaseLe : chip.numVars ≤ plan.base chip := by
    unfold ChipPlan.base; split <;> omega
  have hle : chip.numVars ≤ nVars := Nat.le_trans hbaseLe (nextColumn_le limbs _ pairs)
  simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at formed
  obtain ⟨⟨⟨⟨hIn, hOut⟩, hCon⟩, hSend⟩, hMem⟩ := formed
  simp only [compileChip, Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    by_cases hrec : plan.recursive = true
    · simp only [hrec, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact decide_eq_true (Nat.lt_of_lt_of_le (hIn v hv) hle)
      · have hnx : chip.numVars + 1 ≤ nVars := by
          have h1 := nextColumn_le limbs (plan.base chip) pairs
          simpa [ChipPlan.base, hrec, nVars] using h1
        exact decide_eq_true (Nat.lt_of_succ_le hnx)
    · simp only [hrec, ↓reduceIte] at hv
      exact decide_eq_true (Nat.lt_of_lt_of_le (hIn v hv) hle)
  · intro e he
    exact arithExpr_inBounds_mono hle (hOut e he)
  · intro e he
    exact arithExpr_inBounds_mono hle (hCon e he)
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · by_cases hrec : plan.recursive = true
      · have hdepthLt : chip.numVars < nVars := by
          have hnx : chip.numVars + 1 ≤ nVars := by
            have h1 := nextColumn_le limbs (plan.base chip) pairs
            simpa [ChipPlan.base, hrec, nVars] using h1
          exact Nat.lt_of_succ_le hnx
        exact mainSends_inBounds limbs chip.numVars nVars hdepthLt (plan.base chip) pairs le_rfl
          (fun p hp => send_inBounds_mono hle (hSend p.1 (List.of_mem_zip hp).1)) s hs
      · have hnoDepth : ∀ p ∈ pairs, p.2 ≠ .exact ∧ p.2 ≠ .gap := by
          intro p hp
          exact ⟨fun he => hrec (hdepthUse p hp (Or.inl he)),
            fun hg => hrec (hdepthUse p hp (Or.inr hg))⟩
        suffices ∀ (col : Nat) (ps : List (Send F × SlotKind)),
            nextColumn limbs col ps ≤ nVars →
            (∀ p ∈ ps, p.1.inBounds nVars = true) →
            (∀ p ∈ ps, p.2 ≠ .exact ∧ p.2 ≠ .gap) →
            ∀ s' ∈ mainSends limbs (.var chip.numVars) col ps, s'.inBounds nVars = true from
          this (plan.base chip) pairs le_rfl
            (fun p hp => send_inBounds_mono hle (hSend p.1 (List.of_mem_zip hp).1)) hnoDepth s hs
        intro col ps
        induction ps generalizing col with
        | nil => intro _ _ _ _ hs'; simp [mainSends] at hs'
        | cons hd rest ih =>
            rcases hd with ⟨send, kind⟩
            intro hnx hin hnd s' hs'
            simp only [mainSends, List.mem_cons] at hs'
            rcases hs' with rfl | hs'
            · have hsIn := hin (send, kind) List.mem_cons_self
              have hk := hnd (send, kind) List.mem_cons_self
              have hcolEnd : col + kind.width limbs ≤ nVars :=
                Nat.le_trans (nextColumn_le limbs (col + kind.width limbs) rest) hnx
              cases kind with
              | plain => exact hsIn
              | exact => exact absurd rfl hk.1
              | gap => exact absurd rfl hk.2
              | external =>
                  simp only [Send.extend, extra, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
                    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append, List.mem_singleton] at hsIn ⊢
                  refine ⟨hsIn.1, fun e he => ?_⟩
                  rcases he with he | rfl
                  · exact hsIn.2 e he
                  · simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
                      decide_eq_true_eq]
                    simp only [SlotKind.width] at hcolEnd
                    exact Nat.lt_of_succ_le hcolEnd
            · exact ih (col + kind.width limbs) hnx
                (fun p hp => hin p (List.mem_cons_of_mem _ hp))
                (fun p hp => hnd p (List.mem_cons_of_mem _ hp)) s' hs'
    · exact rangeSends_inBounds limbs nVars (plan.base chip) pairs le_rfl
        (fun p hp => by
          have hsIn := send_inBounds_mono hle (hSend p.1 (List.of_mem_zip hp).1)
          simp only [Send.inBounds, Bool.and_eq_true] at hsIn
          exact hsIn.1.2) s hs
  · intro m hm
    exact memoryLookup_inBounds_mono hle (hMem m hm)

private theorem slot_intra_recursive {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source) {chip : Chip F} (hchip : chip ∈ source.chips)
    {send : Send F} {kind : SlotKind}
    (hpair : (send, kind) ∈ chip.sends.zip (cfg.plan chip.name).slots)
    (hk : kind = .exact ∨ kind = .gap) :
    cfg.recursive chip.name = true ∧ cfg.recursive send.channel = true := by
  have hok := facts.slot chip hchip (send, kind) hpair
  unfold Structural.slotOK at hok
  rcases Bool.or_eq_true_iff.mp hok with hdepth | hexempt
  · unfold slotOK at hdepth
    cases hfind : source.findChip? send.channel with
    | none =>
        simp only [hfind, decide_eq_true_eq] at hdepth
        rcases hk with rfl | rfl <;> simp at hdepth
    | some _ =>
        simp only [hfind] at hdepth
        rcases hk with rfl | rfl <;>
          exact ⟨(of_decide_eq_true hdepth).1, (of_decide_eq_true hdepth).2.1⟩
  · simp only [Bool.and_eq_true] at hexempt
    have hp : (kind == SlotKind.plain) = true := hexempt.1.1.1.1.1
    rcases hk with rfl | rfl <;> cases hp

/-- `Depth.system cfg source` preserves `System.WellFormed` under `Structural.Facts cfg source`. -/
theorem system_wellFormed {cfg : Config} {source : System F}
    (wf : source.WellFormed) (facts : Structural.Facts cfg source) :
    (system cfg source).WellFormed := by
  refine ⟨?_, ?_⟩
  · have hnames : ((system cfg source).chips.map Chip.name) = source.chips.map Chip.name := by
      simp [system, compileChip]
    rw [hnames]
    exact wf.1
  · intro c hc
    obtain ⟨chip, hchip, rfl⟩ := List.mem_map.mp hc
    apply compileChip_wellFormed cfg.limbs (cfg.plan chip.name) chip (facts.formed chip hchip)
    intro pair hpair hkind
    exact (slot_intra_recursive facts hchip hpair hkind).1

/-! ## 2. Static Range-Map Claims (`rangeMessage_mapClaim`) -/

private theorem encode_unit (decls : Declarations) :
    (Constant.toValue (.tuple [] : Constant F)).encode decls = some unitWire := by
  have hlay : decls.layout (.tuple []) = .ok (.tuple []) := by
    simp [Declarations.layout, Ty.checkNames, Declarations.expand, Ty.layoutWith,
      bind, Except.bind, pure, Except.pure]
  simp [show (Constant.toValue : Constant F → Value F F) = Value.mapAddress Empty.elim from rfl,
    Value.mapAddress, Value.encode, Value.wellFormed, Value.type, hlay, Except.toOption,
    Layout.encode, Layout.encodeList, unitWire, pure]

private theorem findTable_rangeInput {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source) {width : Nat} (inside : width ∈ cfg.limbs) :
    ({ functions := [], enums := source.enums,
       tables := source.tables ++ cfg.limbs.dedup.flatMap rangeTables,
       maps := source.maps ++ cfg.limbs.dedup.map rangeDecl } : Program F).findTable?
        (rangeInputs width) = some (rangeInputTable width) := by
  simp only [Program.findTable?, List.find?_append]
  have hnone : source.tables.find? (·.name == rangeInputs width) = none := by
    apply List.find?_eq_none.mpr
    intro t ht heq
    have hname : t.name = rangeInputs width := beq_iff_eq.mp heq
    exact facts.tables.tableName t ht (hname ▸ mem_names inside (by simp [rangeNames]))
  rw [hnone, Option.none_or]
  have hmem : rangeInputTable (F := F) width ∈ cfg.limbs.dedup.flatMap rangeTables :=
    List.mem_flatMap.mpr ⟨width, List.mem_dedup.mpr inside, by simp [rangeTables]⟩
  cases hfind : (cfg.limbs.dedup.flatMap (rangeTables (F := F))).find? (·.name == rangeInputs width) with
  | none =>
      exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp [rangeInputTable])
  | some t =>
      have htMem := List.mem_of_find?_eq_some hfind
      have htName : t.name = rangeInputs width := by simpa using List.find?_some hfind
      obtain ⟨w', hw', htIn⟩ := List.mem_flatMap.mp htMem
      simp only [rangeTables, List.mem_cons, List.not_mem_nil, or_false] at htIn
      rcases htIn with rfl | rfl
      · have hwEq : w' = width := names_inj facts.tables.nodup hw' (List.mem_dedup.mpr inside)
          (name := rangeInputs w') (by simp [rangeNames])
          (by rw [show rangeInputs w' = rangeInputs width from htName]; simp [rangeNames])
        subst hwEq; rfl
      · have hwEq : w' = width := names_inj facts.tables.nodup hw' (List.mem_dedup.mpr inside)
          (name := rangeUnits w') (by simp [rangeNames])
          (by rw [show rangeUnits w' = rangeInputs width from htName]; simp [rangeNames])
        subst hwEq
        have hown := names_own facts.tables.nodup hw'
        simp [rangeNames, rangeUnitTable] at hown htName
        exact absurd htName.symm hown.2

private theorem findTable_rangeUnit {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source) {width : Nat} (inside : width ∈ cfg.limbs) :
    ({ functions := [], enums := source.enums,
       tables := source.tables ++ cfg.limbs.dedup.flatMap rangeTables,
       maps := source.maps ++ cfg.limbs.dedup.map rangeDecl } : Program F).findTable?
        (rangeUnits width) = some (rangeUnitTable width) := by
  simp only [Program.findTable?, List.find?_append]
  have hnone : source.tables.find? (·.name == rangeUnits width) = none := by
    apply List.find?_eq_none.mpr
    intro t ht heq
    have hname : t.name = rangeUnits width := beq_iff_eq.mp heq
    exact facts.tables.tableName t ht (hname ▸ mem_names inside (by simp [rangeNames]))
  rw [hnone, Option.none_or]
  have hmem : rangeUnitTable (F := F) width ∈ cfg.limbs.dedup.flatMap rangeTables :=
    List.mem_flatMap.mpr ⟨width, List.mem_dedup.mpr inside, by simp [rangeTables]⟩
  cases hfind : (cfg.limbs.dedup.flatMap (rangeTables (F := F))).find? (·.name == rangeUnits width) with
  | none =>
      exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp [rangeUnitTable])
  | some t =>
      have htMem := List.mem_of_find?_eq_some hfind
      have htName : t.name = rangeUnits width := by simpa using List.find?_some hfind
      obtain ⟨w', hw', htIn⟩ := List.mem_flatMap.mp htMem
      simp only [rangeTables, List.mem_cons, List.not_mem_nil, or_false] at htIn
      rcases htIn with rfl | rfl
      · have hwEq : w' = width := names_inj facts.tables.nodup hw' (List.mem_dedup.mpr inside)
          (name := rangeInputs w') (by simp [rangeNames])
          (by rw [show rangeInputs w' = rangeUnits width from htName]; simp [rangeNames])
        subst hwEq
        have hown := names_own facts.tables.nodup hw'
        simp [rangeNames, rangeInputTable] at hown htName
        exact absurd htName hown.2
      · have hwEq : w' = width := names_inj facts.tables.nodup hw' (List.mem_dedup.mpr inside)
          (name := rangeUnits w') (by simp [rangeNames])
          (by rw [show rangeUnits w' = rangeUnits width from htName]; simp [rangeNames])
        subst hwEq; rfl

/-- Every natural number `n < 2 ^ width` for `width ∈ cfg.limbs` is a static `MapClaim`
of `Depth.system cfg source`. -/
theorem rangeMessage_mapClaim {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source) {width n : Nat}
    (inside : width ∈ cfg.limbs) (hlt : n < 2 ^ width) :
    (system cfg source).MapClaim (rangeMessage width (n : F)) := by
  rw [mapClaim_iff]
  refine ⟨rangeDecl width, List.mem_append_right _ (List.mem_map.mpr ⟨width, List.mem_dedup.mpr inside, rfl⟩),
    ⟨[.field (n : F)], .tuple []⟩, ?_, ?_⟩
  · rw [mapEntry_mem_iff]
    unfold Program.mapRows
    simp only [system, rangeDecl]
    rw [findTable_rangeInput facts inside, findTable_rangeUnit facts inside]
    simp only [rangeInputTable, rangeUnitTable]
    have hmemZip := List.getElem_mem (n := n)
      (l := ((List.range (2 ^ width)).map fun (k : Nat) =>
          (Value.tuple [Value.field (k : F)] : Constant F)).zip
        ((List.range (2 ^ width)).map fun _ => (Value.tuple [] : Constant F)))
      (by simp [hlt])
    simpa [List.getElem_zip, hlt] using hmemZip
  · simp [encodeMapEntry, rangeDecl, rangeMessage, encode_field, encode_unit,
      bind, Option.bind, pure]

/-! ## 3. Mixed-Radix Gap Limb Decomposition -/

/-- Decompose `n : Nat` into mixed-radix limbs matching `gapExpr` (low limb first). -/
def gapLimbsExact : List Nat → Nat → List Nat
  | [], _ => []
  | width :: widths, n => (n % 2 ^ width) :: gapLimbsExact widths (n / 2 ^ width)

theorem gapLimbsExact_length (limbs : List Nat) (n : Nat) :
    (gapLimbsExact limbs n).length = limbs.length := by
  induction limbs generalizing n with
  | nil => rfl
  | cons w ws ih => simp [gapLimbsExact, ih]

theorem gapLimbs_lt (limbs : List Nat) (n : Nat) :
    ∀ (k : Nat) (hk : k < limbs.length),
      (gapLimbsExact limbs n)[k]'(by rw [gapLimbsExact_length]; exact hk) < 2 ^ limbs[k] := by
  induction limbs generalizing n with
  | nil => intro k hk; cases hk
  | cons w ws ih =>
      intro k hk
      cases k with
      | zero =>
          simp only [gapLimbsExact, List.getElem_cons_zero]
          exact Nat.mod_lt n (Nat.two_pow_pos w)
      | succ k' =>
          simp only [gapLimbsExact, List.getElem_cons_succ]
          exact ih (n / 2 ^ w) k' (Nat.lt_of_succ_lt_succ hk)

theorem gapExpr_denote_limbs :
    ∀ (limbs : List Nat) (col n : Nat), n < 2 ^ limbs.sum → ∀ (b : Var → F),
      (∀ (k : Nat) (hk : k < limbs.length),
        b (col + k) = (((gapLimbsExact limbs n)[k]'(by rw [gapLimbsExact_length]; exact hk) : Nat) : F)) →
      (gapExpr limbs col).denote b = (n : F)
  | [], _, n, hn, _, _ => by
      simp only [List.sum_nil, Nat.pow_zero] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp [gapExpr, Scalar.Circuit.ArithExpr.denote]
  | w :: ws, col, n, hn, b, hlim => by
      have hdiv : n / 2 ^ w < 2 ^ ws.sum := by
        rw [List.sum_cons, Nat.pow_add] at hn
        exact Nat.div_lt_of_lt_mul hn
      have ih := gapExpr_denote_limbs ws (col + 1) (n / 2 ^ w) hdiv b (fun k hk => by
        have h := hlim (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, gapLimbsExact] using h)
      have h0 := hlim 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero, gapLimbsExact, List.getElem_cons_zero] at h0
      simp only [gapExpr, Scalar.Circuit.ArithExpr.denote]
      change b col + ((2 ^ w : Nat) : F) * (gapExpr ws (col + 1)).denote b = (n : F)
      rw [h0, ih]
      have hnat : n % 2 ^ w + 2 ^ w * (n / 2 ^ w) = n := by
        have := Nat.div_add_mod n (2 ^ w)
        omega
      calc
        ((n % 2 ^ w : Nat) : F) + ((2 ^ w : Nat) : F) * ((n / 2 ^ w : Nat) : F)
            = ((n % 2 ^ w + 2 ^ w * (n / 2 ^ w) : Nat) : F) := by push_cast; ring
        _ = (n : F) := by rw [hnat]

/-! ## 4. Honest `.exact`-Slot Exclusivity & Depth-Lifted Messages -/

/-- Append depth word `d` to a message iff `cfg.recursive m.channel = true`. -/
def liftMsg (cfg : Config) (m : Message F) (d : Nat) : Message F :=
  if cfg.recursive m.channel then
    ⟨m.channel, m.args ++ [⟨.field, [(d : F)]⟩], m.result⟩
  else m

@[simp] theorem liftMsg_channel (cfg : Config) (m : Message F) (d : Nat) :
    (liftMsg cfg m d).channel = m.channel := by
  unfold liftMsg; split <;> rfl

theorem erase_liftMsg (cfg : Config) (m : Message F) (d : Nat) :
    erase cfg (liftMsg cfg m d) = m := by
  unfold liftMsg erase
  split <;> simp_all

theorem liftMsg_wellFormed (cfg : Config) (decls : Declarations) {m : Message F} (d : Nat)
    (hwf : m.WellFormed decls) : (liftMsg cfg m d).WellFormed decls := by
  unfold liftMsg
  split
  · refine ⟨fun arg harg => ?_, hwf.2⟩
    rcases List.mem_append.mp harg with h1 | h2
    · exact hwf.1 arg h1
    · simp only [List.mem_singleton] at h2; subst h2
      refine ⟨.field (d : F), ?_⟩
      simp [WireValue.decode, Declarations.layout_field, Except.toOption, Layout.decode,
        Value.hasType, Value.type, Value.wellFormed]
  · exact hwf

theorem liftMsg_publicArguments (cfg : Config) (decls : Declarations) {m : Message F} (d : Nat)
    (hpub : m.PublicArguments decls) : (liftMsg cfg m d).PublicArguments decls := by
  unfold liftMsg
  split
  · intro arg harg
    rcases List.mem_append.mp harg with h1 | h2
    · exact hpub arg h1
    · simp only [List.mem_singleton] at h2; subst h2
      simp [Ty.pointerFree, Declarations.layout_field, Layout.pointerFree]
  · exact hpub

/-- Honesty condition for `.exact` slots (`Depth/Basic.lean:31-32`):
whenever an `.exact` intra-SCC send fires on a constraint-satisfying assignment of `chip`,
no other intra-SCC send (`.exact` or `.gap`) fires on that same row.
Holds vacuously when no slot is `.exact` or when every chip has at most one intra-SCC slot. -/
def ExactHonest (cfg : Config) (source : System F) : Prop :=
  ∀ chip ∈ source.chips, ∀ a : Var → F, Satisfies chip.constraints a →
    let pairs := chip.sends.zip (cfg.plan chip.name).slots
    ∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length),
      i ≠ j →
      (pairs[i]'hi).2 = .exact →
      (pairs[i]'hi).1.enable.denote a = 1 →
      ((pairs[j]'hj).2 = .exact ∨ (pairs[j]'hj).2 = .gap) →
      (pairs[j]'hj).1.enable.denote a ≠ 1

/-- Any configuration with no `.exact` slots trivially satisfies `ExactHonest`. -/
theorem exactHonest_of_no_exact {cfg : Config} {source : System F}
    (h : ∀ chip ∈ source.chips, ∀ k ∈ (cfg.plan chip.name).slots, k ≠ .exact) :
    ExactHonest cfg source := by
  intro chip hchip _ _ pairs i _ hi _ _ hex
  exact absurd hex (h chip hchip _ (List.of_mem_zip (List.getElem_mem hi)).2)

/-- Any configuration where no chip is recursive trivially satisfies `ExactHonest` under
`Structural.Facts`. -/
theorem exactHonest_of_nonrecursive {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source)
    (h : ∀ chip ∈ source.chips, cfg.recursive chip.name = false) :
    ExactHonest cfg source := by
  apply exactHonest_of_no_exact
  intro chip hchip k hk hex
  subst hex
  have hlen := facts.length chip hchip
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hk
  have hpLen : idx < (chip.sends.zip (cfg.plan chip.name).slots).length := by
    simp [List.length_zip, hlen]; omega
  have hpair := List.getElem_mem hpLen
  have hidxS : idx < chip.sends.length := by omega
  have hpairEq : (chip.sends.zip (cfg.plan chip.name).slots)[idx]'hpLen =
      (chip.sends[idx]'hidxS, SlotKind.exact) := by
    simp [List.getElem_zip, hget]
  rw [hpairEq] at hpair
  have hrec := (slot_intra_recursive facts hchip hpair (Or.inl rfl)).1
  rw [h chip hchip] at hrec
  cases hrec

/-! ## 5. Forward Lifting of Finite Derivations Through `Depth.system` -/

private theorem slot_recursive_iff {cfg : Config} {source : System F}
    (facts : Structural.Facts cfg source) {chip : Chip F} (hchip : chip ∈ source.chips)
    {send : Send F} {kind : SlotKind}
    (hpair : (send, kind) ∈ chip.sends.zip (cfg.plan chip.name).slots) :
    kind = .plain ↔ cfg.recursive send.channel = false :=
  (Structural.slot_spec (facts.slot chip hchip (send, kind) hpair)).1

private theorem map_fst_zip_eq {α β : Type*} {xs : List α} {ys : List β}
    (h : ys.length = xs.length) : (xs.zip ys).map Prod.fst = xs :=
  List.map_fst_zip h.symm.le

/-- Witness column values allocated to a single call slot `(send, kind)`. -/
private def slotHere (limbs : List Nat) (maxIntra : Nat) (a : Var → F)
    (send : Send F) (kind : SlotKind) (d : send.enable.denote a = 1 → Nat) : List F :=
  match kind with
  | .plain => []
  | .exact => []
  | .external =>
      if h : send.enable.denote a = 1 then [(d h : F)] else [0]
  | .gap =>
      if h : send.enable.denote a = 1 then
        List.map (Nat.cast (R := F)) (gapLimbsExact limbs (maxIntra - d h))
      else List.replicate limbs.length 0

private theorem slotHere_length (limbs : List Nat) (maxIntra : Nat) (a : Var → F)
    (send : Send F) (kind : SlotKind) (d : send.enable.denote a = 1 → Nat) :
    (slotHere limbs maxIntra a send kind d).length = kind.width limbs := by
  cases kind with
  | plain => rfl
  | exact => rfl
  | external =>
      simp only [slotHere, SlotKind.width]
      split <;> rfl
  | gap =>
      simp only [slotHere, SlotKind.width]
      split <;> simp [gapLimbsExact_length]

/-- Build per-slot witness values for `pairs`, given a child depth for every enabled slot. -/
private def slotValues (limbs : List Nat) (maxIntra : Nat) (a : Var → F) :
    (ps : List (Send F × SlotKind)) →
    ((i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat) →
    List F
  | [], _ => []
  | (send, kind) :: rest, childDepth =>
      slotHere limbs maxIntra a send kind (childDepth 0 (Nat.zero_lt_succ _)) ++
        slotValues limbs maxIntra a rest (fun i hi => childDepth (i + 1) (Nat.succ_lt_succ hi))

private theorem slotValues_length (limbs : List Nat) (maxIntra : Nat) (a : Var → F) :
    ∀ (ps : List (Send F × SlotKind))
      (cd : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat)
      (col : Nat),
      col + (slotValues limbs maxIntra a ps cd).length = nextColumn limbs col ps
  | [], _, _ => by simp [slotValues, nextColumn]
  | (send, kind) :: rest, cd, col => by
      simp only [slotValues, nextColumn, List.length_append]
      rw [← Nat.add_assoc, slotHere_length]
      exact slotValues_length limbs maxIntra a rest _ (col + kind.width limbs)

/-- Match a `Derivations` forest over `(ps.map Prod.fst).filterMap (enabled a)` to each
enabled index in `ps`, producing a lifted child derivation + depth for every enabled slot
while preserving total row count and maximum height. -/
private theorem peelForest {cfg : Config} {source : System F} {rom : WireROM F}
    (a : Var → F) (B : Nat)
    (liftOne : ∀ {m : Message F} (t : Derivation source rom m),
      t.height ≤ B → t.height ≤ 2 ^ cfg.bits →
      ∃ d : Nat, d ≤ t.height ∧
        ∃ t' : Derivation (system cfg source) rom (liftMsg cfg m d),
          t'.rows.length = t.rows.length ∧ t'.height = t.height) :
    ∀ (ps : List (Send F × SlotKind))
      (forest : Derivations source rom ((ps.map Prod.fst).filterMap (enabled a))),
      forest.height ≤ B → forest.height ≤ 2 ^ cfg.bits →
      ∃ (childDepth : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat),
        (∀ (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
          childDepth i hi hon ≤ forest.height) ∧
        ∀ (col : Nat) (dCaller : Nat) (maxIntra : Nat) (b : Var → F)
          (depthCol : Nat) (hrec : ∀ p ∈ ps, (p.2 = .exact ∨ p.2 = .gap) → dCaller = maxIntra + 1)
          (hdepthB : ∀ p ∈ ps, (p.2 = .exact ∨ p.2 = .gap) → b depthCol = (dCaller : F))
          (hagree : ∀ p ∈ ps, (p.1.enable.denote b = p.1.enable.denote a) ∧
            (p.1.enable.denote a = 1 → p.1.message b = p.1.message a))
          (hkinds : ∀ p ∈ ps, (p.2 = .plain ↔ cfg.recursive p.1.channel = false))
          (hexact : ∀ (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
            (ps[i]'hi).2 = .exact → childDepth i hi hon = maxIntra)
          (hgapLe : ∀ (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
            (ps[i]'hi).2 = .gap → childDepth i hi hon ≤ maxIntra)
          (hmaxBound : maxIntra < 2 ^ cfg.bits)
          (hvals : ∀ (k : Nat) (hk : k < (slotValues cfg.limbs maxIntra a ps childDepth).length),
            b (col + k) = (slotValues cfg.limbs maxIntra a ps childDepth)[k]'hk),
          ∃ lifted : Derivations (system cfg source) rom
              ((mainSends cfg.limbs (.var depthCol) col ps).filterMap (enabled b)),
            lifted.rows.length = forest.rows.length ∧ lifted.height = forest.height
  | [], .nil, _, _ => by
      refine ⟨(fun _ hi _ => nomatch hi), (fun _ hi _ => nomatch hi), ?_⟩
      intro _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨.nil, rfl, rfl⟩
  | (send, kind) :: rest, forest, hbB, hbh => by
      by_cases hon : send.enable.denote a = 1
      · have hfilt : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        cases hfor : castDerivs hfilt forest with
        | cons head tail =>
            have hrowsF : forest.rows.length = head.rows.length + tail.rows.length := by
              have h1 := congrArg List.length (castDerivs_rows hfilt forest)
              rw [hfor] at h1
              simpa [Derivations.rows] using h1.symm
            have hheightF : forest.height = max head.height tail.height := by
              have h1 := castDerivs_height hfilt forest
              rw [hfor] at h1
              simpa [Derivations.height] using h1.symm
            have hheadH : head.height ≤ forest.height := by rw [hheightF]; exact Nat.le_max_left _ _
            have htailH : tail.height ≤ forest.height := by rw [hheightF]; exact Nat.le_max_right _ _
            obtain ⟨d0, hd0Le, t0, ht0Rows, ht0Height⟩ :=
              liftOne head (hheadH.trans hbB) (hheadH.trans hbh)
            obtain ⟨cdTail, hcdTailLe, htailBuild⟩ :=
              peelForest a B liftOne rest tail (htailH.trans hbB) (htailH.trans hbh)
            let cd : (i : Nat) → (hi : i < ((send, kind) :: rest).length) →
                (((send, kind) :: rest)[i]'hi).1.enable.denote a = 1 → Nat :=
              fun i hi h =>
                match i with
                | 0 => d0
                | j + 1 => cdTail j (Nat.lt_of_succ_lt_succ hi) h
            refine ⟨cd, ?_, ?_⟩
            · intro i hi h
              cases i with
              | zero => exact hd0Le.trans hheadH
              | succ j => exact (hcdTailLe j (Nat.lt_of_succ_lt_succ hi) h).trans htailH
            · intro col dCaller maxIntra b depthCol hrec hdepthB hagree hkinds hexact hgapLe
                hmaxBound hvals
              have hhereLen :
                  (slotHere cfg.limbs maxIntra a send kind (cd 0 (Nat.zero_lt_succ _))).length =
                    kind.width cfg.limbs :=
                slotHere_length cfg.limbs maxIntra a send kind _
              have htailVals : ∀ (k : Nat)
                  (hk : k < (slotValues cfg.limbs maxIntra a rest cdTail).length),
                  b (col + kind.width cfg.limbs + k) =
                    (slotValues cfg.limbs maxIntra a rest cdTail)[k]'hk := by
                intro k hk
                have htot : kind.width cfg.limbs + k <
                    (slotValues cfg.limbs maxIntra a ((send, kind) :: rest) cd).length := by
                  simp only [slotValues, List.length_append]
                  rw [hhereLen]
                  exact Nat.add_lt_add_left hk _
                have hv := hvals (kind.width cfg.limbs + k) htot
                rw [Nat.add_assoc, hv]
                simp only [slotValues]
                rw [List.getElem_append_right (by rw [hhereLen]; exact Nat.le_add_right _ _)]
                congr 1
                rw [hhereLen, Nat.add_sub_cancel_left]
              obtain ⟨liftedTail, hltRows, hltHeight⟩ := htailBuild (col + kind.width cfg.limbs)
                dCaller maxIntra b depthCol
                (fun p hp => hrec p (List.mem_cons_of_mem _ hp))
                (fun p hp => hdepthB p (List.mem_cons_of_mem _ hp))
                (fun p hp => hagree p (List.mem_cons_of_mem _ hp))
                (fun p hp => hkinds p (List.mem_cons_of_mem _ hp))
                (fun i hi h => hexact (i + 1) (Nat.succ_lt_succ hi) h)
                (fun i hi h => hgapLe (i + 1) (Nat.succ_lt_succ hi) h)
                hmaxBound htailVals
              have hag0 := hagree (send, kind) List.mem_cons_self
              have honB : send.enable.denote b = 1 := hag0.1.trans hon
              have hmsgB : send.message b = send.message a := hag0.2 hon
              have hk0 := hkinds (send, kind) List.mem_cons_self
              have hheadMsg :
                  (Send.extend send (extra cfg.limbs (.var depthCol) kind col)).message b =
                    liftMsg cfg (send.message a) d0 := by
                cases kind with
                | plain =>
                    have hnr : cfg.recursive send.channel = false := hk0.mp rfl
                    simp only [Send.extend, extra, hmsgB]
                    simp [liftMsg, Send.message, hnr]
                | exact =>
                    have hrecS : cfg.recursive send.channel = true := by
                      cases hr : cfg.recursive send.channel
                      · exact absurd (hk0.mpr hr) (by simp)
                      · rfl
                    have hdC : dCaller = maxIntra + 1 :=
                      hrec (send, .exact) List.mem_cons_self (Or.inl rfl)
                    have hbD : b depthCol = (dCaller : F) :=
                      hdepthB (send, .exact) List.mem_cons_self (Or.inl rfl)
                    have hd0Eq : d0 = maxIntra :=
                      hexact 0 (Nat.zero_lt_succ _) hon rfl
                    have hword : ArithExpr.denote b (ArithExpr.sub (ArithExpr.var depthCol) (ArithExpr.const (1 : F))) =
                        (d0 : F) := by
                      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hbD, hdC, hd0Eq]
                      push_cast; ring
                    simp only [extra]
                    rw [extend_message, hmsgB, hword]
                    simp [liftMsg, Send.message, hrecS]
                | gap =>
                    have hrecS : cfg.recursive send.channel = true := by
                      cases hr : cfg.recursive send.channel
                      · exact absurd (hk0.mpr hr) (by simp)
                      · rfl
                    have hdC : dCaller = maxIntra + 1 :=
                      hrec (send, .gap) List.mem_cons_self (Or.inr rfl)
                    have hbD : b depthCol = (dCaller : F) :=
                      hdepthB (send, .gap) List.mem_cons_self (Or.inr rfl)
                    have hd0LeM : d0 ≤ maxIntra :=
                      hgapLe 0 (Nat.zero_lt_succ _) hon rfl
                    have hgapLt : maxIntra - d0 < 2 ^ cfg.limbs.sum := by
                      simp only [Config.bits] at hmaxBound; omega
                    have hgapVal : (gapExpr cfg.limbs col).denote b = ((maxIntra - d0 : Nat) : F) := by
                      apply gapExpr_denote_limbs cfg.limbs col (maxIntra - d0) hgapLt b
                      intro k hk
                      have hkHere : k < (slotHere cfg.limbs maxIntra a send .gap
                          (cd 0 (Nat.zero_lt_succ _))).length := by
                        rw [slotHere_length]; exact hk
                      have hkTot : k < (slotValues cfg.limbs maxIntra a ((send, .gap) :: rest) cd).length := by
                        simp only [slotValues, List.length_append]
                        exact Nat.lt_of_lt_of_le hkHere (Nat.le_add_right _ _)
                      have hv := hvals k hkTot
                      rw [hv]
                      simp only [slotValues]
                      rw [List.getElem_append_left hkHere]
                      simp only [slotHere, hon, ↓reduceDIte, List.getElem_map, cd]
                    have hword : ArithExpr.denote b
                        (ArithExpr.sub (ArithExpr.sub (ArithExpr.var depthCol) (ArithExpr.const (1 : F)))
                          (gapExpr cfg.limbs col)) = (d0 : F) := by
                      change (b depthCol - 1) - (gapExpr cfg.limbs col).denote b = (d0 : F)
                      rw [hbD, hdC, hgapVal, Nat.cast_sub hd0LeM]
                      push_cast; ring
                    simp only [extra]
                    rw [extend_message, hmsgB, hword]
                    simp [liftMsg, Send.message, hrecS]
                | external =>
                    have hrecS : cfg.recursive send.channel = true := by
                      cases hr : cfg.recursive send.channel
                      · exact absurd (hk0.mpr hr) (by simp)
                      · rfl
                    have h0Here : 0 < (slotHere cfg.limbs maxIntra a send .external
                        (cd 0 (Nat.zero_lt_succ _))).length := by
                      rw [slotHere_length]; simp [SlotKind.width]
                    have h0Tot : 0 < (slotValues cfg.limbs maxIntra a ((send, .external) :: rest) cd).length := by
                      simp only [slotValues, List.length_append]
                      exact Nat.lt_of_lt_of_le h0Here (Nat.le_add_right _ _)
                    have hv := hvals 0 h0Tot
                    simp only [Nat.add_zero, slotValues] at hv
                    rw [List.getElem_append_left h0Here] at hv
                    simp only [slotHere, hon, ↓reduceDIte, List.getElem_cons_zero, cd] at hv
                    simp only [extra]
                    rw [extend_message, hmsgB]
                    simp only [liftMsg, hrecS, ↓reduceIte, Send.message,
                      Scalar.Circuit.ArithExpr.denote, hv]
              have hfiltB :
                  (mainSends cfg.limbs (.var depthCol) col ((send, kind) :: rest)).filterMap (enabled b) =
                    liftMsg cfg (send.message a) d0 ::
                      (mainSends cfg.limbs (.var depthCol) (col + kind.width cfg.limbs) rest).filterMap
                        (enabled b) := by
                simp only [mainSends, List.filterMap_cons, enabled, extend_enable, honB,
                  ↓reduceIte, hheadMsg]
              refine ⟨castDerivs hfiltB.symm (Derivations.cons t0 liftedTail), ?_, ?_⟩
              · rw [castDerivs_rows]
                simp only [Derivations.rows, List.length_append, ht0Rows, hltRows, hrowsF]
              · rw [castDerivs_height]
                simp only [Derivations.height, ht0Height, hltHeight, hheightF]
      · have hfilt : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        set tailF := castDerivs hfilt forest
        have htailR : tailF.rows = forest.rows := castDerivs_rows hfilt forest
        have htailH : tailF.height = forest.height := castDerivs_height hfilt forest
        obtain ⟨cdTail, hcdTailLe, htailBuild⟩ :=
          peelForest a B liftOne rest tailF (htailH.symm ▸ hbB) (htailH.symm ▸ hbh)
        let cd : (i : Nat) → (hi : i < ((send, kind) :: rest).length) →
            (((send, kind) :: rest)[i]'hi).1.enable.denote a = 1 → Nat :=
          fun i hi h =>
            match i with
            | 0 => absurd h hon
            | j + 1 => cdTail j (Nat.lt_of_succ_lt_succ hi) h
        refine ⟨cd, ?_, ?_⟩
        · intro i hi h
          cases i with
          | zero => exact absurd h hon
          | succ j => exact htailH ▸ hcdTailLe j (Nat.lt_of_succ_lt_succ hi) h
        · intro col dCaller maxIntra b depthCol hrec hdepthB hagree hkinds hexact hgapLe
            hmaxBound hvals
          have hhereLen :
              (slotHere cfg.limbs maxIntra a send kind (cd 0 (Nat.zero_lt_succ _))).length =
                kind.width cfg.limbs :=
            slotHere_length cfg.limbs maxIntra a send kind _
          have htailVals : ∀ (k : Nat)
              (hk : k < (slotValues cfg.limbs maxIntra a rest cdTail).length),
              b (col + kind.width cfg.limbs + k) =
                (slotValues cfg.limbs maxIntra a rest cdTail)[k]'hk := by
            intro k hk
            have htot : kind.width cfg.limbs + k <
                (slotValues cfg.limbs maxIntra a ((send, kind) :: rest) cd).length := by
              simp only [slotValues, List.length_append]
              rw [hhereLen]
              exact Nat.add_lt_add_left hk _
            have hv := hvals (kind.width cfg.limbs + k) htot
            rw [Nat.add_assoc, hv]
            simp only [slotValues]
            rw [List.getElem_append_right (by rw [hhereLen]; exact Nat.le_add_right _ _)]
            congr 1
            rw [hhereLen, Nat.add_sub_cancel_left]
          obtain ⟨liftedTail, hltRows, hltHeight⟩ := htailBuild (col + kind.width cfg.limbs)
            dCaller maxIntra b depthCol
            (fun p hp => hrec p (List.mem_cons_of_mem _ hp))
            (fun p hp => hdepthB p (List.mem_cons_of_mem _ hp))
            (fun p hp => hagree p (List.mem_cons_of_mem _ hp))
            (fun p hp => hkinds p (List.mem_cons_of_mem _ hp))
            (fun i hi h => hexact (i + 1) (Nat.succ_lt_succ hi) h)
            (fun i hi h => hgapLe (i + 1) (Nat.succ_lt_succ hi) h)
            hmaxBound htailVals
          have hag0 := hagree (send, kind) List.mem_cons_self
          have hoffB : send.enable.denote b ≠ 1 := by rw [hag0.1]; exact hon
          have hfiltB :
              (mainSends cfg.limbs (.var depthCol) col ((send, kind) :: rest)).filterMap (enabled b) =
                (mainSends cfg.limbs (.var depthCol) (col + kind.width cfg.limbs) rest).filterMap
                  (enabled b) := by
            simp [mainSends, enabled, hoffB]
          refine ⟨castDerivs hfiltB.symm liftedTail, ?_, ?_⟩
          · rw [castDerivs_rows, hltRows, htailR]
          · rw [castDerivs_height, hltHeight, htailH]

private theorem append_derivations_metrics {sys : System F} {rom : WireROM F} :
    ∀ {ms₁ ms₂ : List (Message F)},
      (d₁ : Derivations sys rom ms₁) → (d₂ : Derivations sys rom ms₂) →
      ∃ d : Derivations sys rom (ms₁ ++ ms₂),
        d.rows.length = d₁.rows.length + d₂.rows.length ∧
        d.height = max d₁.height d₂.height
  | _, _, .nil, d₂ => ⟨d₂, by simp [Derivations.rows], by simp [Derivations.height]⟩
  | _, _, .cons hd tl, d₂ => by
      obtain ⟨dRest, hR, hH⟩ := append_derivations_metrics tl d₂
      refine ⟨.cons hd dRest, ?_, ?_⟩
      · simp [Derivations.rows, hR, Nat.add_assoc]
      · simp [Derivations.height, hH, Nat.max_assoc]

/-- Build static table derivations for all enabled range checks in `rangeSends`, with
`rows.length = 0` and `height = 0`. -/
private theorem rangeSends_derivations {cfg : Config} {source : System F} {rom : WireROM F}
    (facts : Structural.Facts cfg source) (maxIntra : Nat) (a b : Var → F) :
    ∀ (col : Nat) (ps : List (Send F × SlotKind))
      (cd : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat)
      (hagree : ∀ p ∈ ps, p.1.enable.denote b = p.1.enable.denote a)
      (hvals : ∀ (k : Nat) (hk : k < (slotValues cfg.limbs maxIntra a ps cd).length),
        b (col + k) = (slotValues cfg.limbs maxIntra a ps cd)[k]'hk),
      ∃ rds : Derivations (system cfg source) rom
          ((rangeSends cfg.limbs col ps).filterMap (enabled b)),
        rds.rows.length = 0 ∧ rds.height = 0
  | _, [], _, _, _ => ⟨.nil, rfl, rfl⟩
  | col, (send, kind) :: rest, cd, hagree, hvals => by
      have hhereLen :
          (slotHere cfg.limbs maxIntra a send kind (cd 0 (Nat.zero_lt_succ _))).length =
            kind.width cfg.limbs :=
        slotHere_length cfg.limbs maxIntra a send kind _
      have htailVals : ∀ (k : Nat)
          (hk : k < (slotValues cfg.limbs maxIntra a rest (fun i hi => cd (i + 1) (Nat.succ_lt_succ hi))).length),
          b (col + kind.width cfg.limbs + k) =
            (slotValues cfg.limbs maxIntra a rest (fun i hi => cd (i + 1) (Nat.succ_lt_succ hi)))[k]'hk := by
        intro k hk
        have htot : kind.width cfg.limbs + k <
            (slotValues cfg.limbs maxIntra a ((send, kind) :: rest) cd).length := by
          simp only [slotValues, List.length_append]
          rw [hhereLen]
          exact Nat.add_lt_add_left hk _
        have hv := hvals (kind.width cfg.limbs + k) htot
        rw [Nat.add_assoc, hv]
        simp only [slotValues]
        rw [List.getElem_append_right (by rw [hhereLen]; exact Nat.le_add_right _ _)]
        congr 1
        rw [hhereLen, Nat.add_sub_cancel_left]
      obtain ⟨rTail, hrTailRows, hrTailH⟩ := rangeSends_derivations (rom := rom) facts maxIntra a b
        (col + kind.width cfg.limbs) rest (fun i hi => cd (i + 1) (Nat.succ_lt_succ hi))
        (fun p hp => hagree p (List.mem_cons_of_mem _ hp)) htailVals
      have hhere : ∃ rHead : Derivations (system cfg source) rom
          (((if kind = .gap then limbChecks cfg.limbs col send.enable else []).filterMap (enabled b))),
          rHead.rows.length = 0 ∧ rHead.height = 0 := by
        by_cases hgap : kind = .gap
        · subst hgap
          rw [if_pos rfl]
          by_cases hon : send.enable.denote a = 1
          · have honB : send.enable.denote b = 1 := (hagree (send, .gap) List.mem_cons_self).trans hon
            set gap := maxIntra - cd 0 (Nat.zero_lt_succ _) hon
            suffices ∀ (ws : List Nat) (c0 : Nat) (m : Nat),
                (∀ w ∈ ws, w ∈ cfg.limbs) →
                (∀ (k : Nat) (hk : k < ws.length),
                  b (c0 + k) = (((gapLimbsExact ws m)[k]'(by rw [gapLimbsExact_length]; exact hk) : Nat) : F)) →
                ∃ rd : Derivations (system cfg source) rom
                    ((limbChecks ws c0 send.enable).filterMap (enabled b)),
                  rd.rows.length = 0 ∧ rd.height = 0 by
              apply this cfg.limbs col gap (fun _ h => h)
              intro k hk
              have hkHere : k < (slotHere cfg.limbs maxIntra a send .gap
                  (cd 0 (Nat.zero_lt_succ _))).length := by
                rw [slotHere_length]; exact hk
              have hkTot : k < (slotValues cfg.limbs maxIntra a ((send, .gap) :: rest) cd).length := by
                simp only [slotValues, List.length_append]
                exact Nat.lt_of_lt_of_le hkHere (Nat.le_add_right _ _)
              have hv := hvals k hkTot
              rw [hv]
              simp only [slotValues]
              rw [List.getElem_append_left hkHere]
              simp only [slotHere, hon, ↓reduceDIte, List.getElem_map, gap]
            intro ws
            induction ws with
            | nil => intro _ _ _ _; exact ⟨.nil, rfl, rfl⟩
            | cons w ws' ihW =>
                intro c0 m hwIn hlim
                have h0 := hlim 0 (Nat.zero_lt_succ _)
                simp only [Nat.add_zero, gapLimbsExact, List.getElem_cons_zero] at h0
                have hclaim : (system cfg source).MapClaim (rangeMessage w (b c0)) := by
                  rw [h0]
                  exact rangeMessage_mapClaim facts (hwIn w List.mem_cons_self)
                    (Nat.mod_lt m (Nat.two_pow_pos w))
                obtain ⟨rdT, hrdR, hrdH⟩ := ihW (c0 + 1) (m / 2 ^ w)
                  (fun w' hw' => hwIn w' (List.mem_cons_of_mem _ hw'))
                  (fun k hk => by
                    have h := hlim (k + 1) (Nat.succ_lt_succ hk)
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, gapLimbsExact] using h)
                have hfCons : (limbChecks (w :: ws') c0 send.enable).filterMap (enabled b) =
                    rangeMessage w (b c0) :: (limbChecks ws' (c0 + 1) send.enable).filterMap (enabled b) := by
                  simp [limbChecks, enabled, honB, rangeSend_message]
                refine ⟨castDerivs hfCons.symm (Derivations.cons (.table hclaim) rdT), ?_, ?_⟩
                · rw [castDerivs_rows]; simp [Derivations.rows, Derivation.rows, hrdR]
                · rw [castDerivs_height]; simp [Derivations.height, Derivation.height, hrdH]
          · have hoffB : send.enable.denote b ≠ 1 := by
              rw [hagree (send, .gap) List.mem_cons_self]; exact hon
            have hempty : (limbChecks cfg.limbs col send.enable).filterMap (enabled b) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro s hs
              have hch : s.enable = send.enable := by
                suffices ∀ (ws : List Nat) (c0 : Nat), ∀ s' ∈ limbChecks ws c0 send.enable,
                    s'.enable = send.enable from this cfg.limbs col s hs
                intro ws
                induction ws with
                | nil => intro _ _ h; cases h
                | cons _ ws' ihW =>
                    intro c0 s' hs'
                    rcases List.mem_cons.mp hs' with rfl | hs'
                    · rfl
                    · exact ihW (c0 + 1) s' hs'
              simp [enabled, hch, hoffB]
            exact ⟨castDerivs hempty.symm .nil,
              by rw [castDerivs_rows]; rfl,
              by rw [castDerivs_height]; rfl⟩
        · rw [if_neg hgap]
          simp only [List.filterMap_nil]
          exact ⟨.nil, rfl, rfl⟩
      obtain ⟨rHead, hrHeadR, hrHeadH⟩ := hhere
      dsimp only [rangeSends]
      rw [List.filterMap_append]
      obtain ⟨d, hdR, hdH⟩ := append_derivations_metrics rHead rTail
      exact ⟨d, by simp [hdR, hrHeadR, hrTailRows], by simp [hdH, hrHeadH, hrTailH]⟩

/-- Maximum child depth across enabled intra-SCC (`.exact` / `.gap`) slots of `ps`. -/
private def maxIntraDepth {a : Var → F} :
    (ps : List (Send F × SlotKind)) →
    ((i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat) → Nat
  | [], _ => 0
  | (send, kind) :: rest, cd =>
      let tailMax := maxIntraDepth rest (fun i hi => cd (i + 1) (Nat.succ_lt_succ hi))
      if h : (kind = .exact ∨ kind = .gap) ∧ send.enable.denote a = 1 then
        max (cd 0 (Nat.zero_lt_succ _) h.2) tailMax
      else tailMax

private theorem le_maxIntraDepth {a : Var → F} :
    ∀ (ps : List (Send F × SlotKind))
      (cd : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat)
      (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
      ((ps[i]'hi).2 = .exact ∨ (ps[i]'hi).2 = .gap) →
      cd i hi hon ≤ maxIntraDepth ps cd
  | [], _, _, hi, _, _ => nomatch hi
  | (send, kind) :: rest, cd, i, hi, hon, hk => by
      cases i with
      | zero =>
          simp only [maxIntraDepth]
          have hcond : (kind = .exact ∨ kind = .gap) ∧ send.enable.denote a = 1 := ⟨hk, hon⟩
          simp only [hcond, ↓reduceDIte]
          exact Nat.le_max_left _ _
      | succ j =>
          simp only [maxIntraDepth]
          have ih := le_maxIntraDepth rest (fun k hk' => cd (k + 1) (Nat.succ_lt_succ hk'))
            j (Nat.lt_of_succ_lt_succ hi) hon hk
          split_ifs
          · exact Nat.le_trans ih (Nat.le_max_right _ _)
          · exact ih

private theorem maxIntraDepth_le {a : Var → F} {B : Nat} :
    ∀ (ps : List (Send F × SlotKind))
      (cd : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat),
      (∀ (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
        cd i hi hon ≤ B) →
      maxIntraDepth ps cd ≤ B
  | [], _, _ => Nat.zero_le B
  | (send, kind) :: rest, cd, hB => by
      simp only [maxIntraDepth]
      have ih := maxIntraDepth_le rest (fun k hk => cd (k + 1) (Nat.succ_lt_succ hk))
        (fun i hi hon => hB (i + 1) (Nat.succ_lt_succ hi) hon)
      split_ifs with h
      · exact Nat.max_le.mpr ⟨hB 0 (Nat.zero_lt_succ _) h.2, ih⟩
      · exact ih

private theorem maxIntraDepth_eq_of_unique {a : Var → F} :
    ∀ (ps : List (Send F × SlotKind))
      (cd : (i : Nat) → (hi : i < ps.length) → (ps[i]'hi).1.enable.denote a = 1 → Nat)
      (i : Nat) (hi : i < ps.length) (hon : (ps[i]'hi).1.enable.denote a = 1),
      ((ps[i]'hi).2 = .exact ∨ (ps[i]'hi).2 = .gap) →
      (∀ (j : Nat) (hj : j < ps.length), j ≠ i →
        ((ps[j]'hj).2 = .exact ∨ (ps[j]'hj).2 = .gap) → (ps[j]'hj).1.enable.denote a ≠ 1) →
      maxIntraDepth ps cd = cd i hi hon
  | [], _, _, hi, _, _, _ => nomatch hi
  | (send, kind) :: rest, cd, i, hi, hon, hk, huniq => by
      have hzeroRest : ∀ (qs : List (Send F × SlotKind))
          (cd' : (k : Nat) → (hk' : k < qs.length) → (qs[k]'hk').1.enable.denote a = 1 → Nat),
          (∀ (k : Nat) (hk' : k < qs.length),
            ((qs[k]'hk').2 = .exact ∨ (qs[k]'hk').2 = .gap) →
            (qs[k]'hk').1.enable.denote a ≠ 1) →
          maxIntraDepth qs cd' = 0 := by
        intro qs
        induction qs with
        | nil => intro _ _; rfl
        | cons q qs' ihQ =>
            intro cd' hnone
            simp only [maxIntraDepth]
            have hnot : ¬((q.2 = .exact ∨ q.2 = .gap) ∧ q.1.enable.denote a = 1) :=
              fun ⟨hkq, honq⟩ => hnone 0 (Nat.zero_lt_succ _) hkq honq
            rw [dif_neg hnot]
            exact ihQ _ (fun k hk' => hnone (k + 1) (Nat.succ_lt_succ hk'))
      cases i with
      | zero =>
          simp only [maxIntraDepth]
          have hcond : (kind = .exact ∨ kind = .gap) ∧ send.enable.denote a = 1 := ⟨hk, hon⟩
          rw [dif_pos hcond]
          rw [hzeroRest rest _ (fun k hk' => huniq (k + 1) (Nat.succ_lt_succ hk') (Nat.succ_ne_zero k))]
          exact Nat.max_zero _
      | succ j =>
          simp only [maxIntraDepth]
          have hnot0 : ¬((kind = .exact ∨ kind = .gap) ∧ send.enable.denote a = 1) :=
            fun ⟨hk0, hon0⟩ => huniq 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero j).symm hk0 hon0
          rw [dif_neg hnot0]
          exact maxIntraDepth_eq_of_unique rest _ j (Nat.lt_of_succ_lt_succ hi) hon hk
            (fun k hk' hne => huniq (k + 1) (Nat.succ_lt_succ hk') (by omega))

private theorem row_assignment_append_left {name : String} {xs ys : List F} {i : Nat}
    (hi : i < xs.length) :
    (Scalar.Circuit.Row.mk name (xs ++ ys)).assignment i = (Scalar.Circuit.Row.mk name xs).assignment i := by
  simp [Row.assignment, Scalar.Circuit.Row.assignment, List.getElem?_append_left hi]

private theorem row_assignment_append_right {name : String} {xs ys : List F} {k : Nat}
    (hk : k < ys.length) :
    (Scalar.Circuit.Row.mk name (xs ++ ys)).assignment (xs.length + k) = ys[k]'hk := by
  simp [Row.assignment, Scalar.Circuit.Row.assignment,
    List.getElem?_append_right (Nat.le_add_right xs.length k), hk]

private theorem arithExpr_denote_agree {n : Nat} {a b : Var → F}
    (hagree : ∀ v < n, b v = a v) :
    ∀ {e : ArithExpr F}, e.inBounds n = true → e.denote b = e.denote a
  | .const _, _ => rfl
  | .var v, hv => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hv
      exact hagree v hv
  | .add x y, hxy => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hxy
      simp [Scalar.Circuit.ArithExpr.denote, arithExpr_denote_agree hagree hxy.1,
        arithExpr_denote_agree hagree hxy.2]
  | .sub x y, hxy => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hxy
      simp [Scalar.Circuit.ArithExpr.denote, arithExpr_denote_agree hagree hxy.1,
        arithExpr_denote_agree hagree hxy.2]
  | .mul x y, hxy => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hxy
      simp [Scalar.Circuit.ArithExpr.denote, arithExpr_denote_agree hagree hxy.1,
        arithExpr_denote_agree hagree hxy.2]

private theorem send_agree_of_inBounds {n : Nat} {a b : Var → F}
    (hagree : ∀ v < n, b v = a v) {s : Send F} (hs : s.inBounds n = true) :
    s.enable.denote b = s.enable.denote a ∧ s.message b = s.message a := by
  simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨arithExpr_denote_agree hagree hs.1.2, ?_⟩
  simp only [Send.message, Message.mk.injEq, true_and]
  constructor
  · apply List.map_congr_left
    intro wv hwv
    cases wv with
    | mk ty ws =>
        simp only [WireValue.map, WireValue.mk.injEq, true_and]
        apply List.map_congr_left
        intro e he
        exact arithExpr_denote_agree hagree (hs.2 e (List.mem_flatMap.mpr ⟨⟨ty, ws⟩, hwv, he⟩))
  · cases hres : s.result with
    | mk ty ws =>
        simp only [WireValue.map, WireValue.mk.injEq, true_and]
        apply List.map_congr_left
        intro v hv
        exact hagree v (hs.1.1 v (by rw [hres]; exact hv))

private theorem derivation_complete_aux {cfg : Config} {source : System F} {rom : WireROM F}
    (facts : Structural.Facts cfg source) (honest : ExactHonest cfg source) :
    ∀ (H : Nat) {root : Message F} (tree : Derivation source rom root),
      tree.height ≤ H → tree.height ≤ 2 ^ cfg.bits →
      ∃ d : Nat, d ≤ tree.height ∧
        ∃ tree' : Derivation (system cfg source) rom (liftMsg cfg root d),
          tree'.rows.length = tree.rows.length ∧ tree'.height = tree.height
  | _, root, .table member, _, _ => by
      have hclaim : (system cfg source).MapClaim root :=
        source_mapClaim (source := Structural.chipless source) facts.tables member
      have hplain : cfg.recursive root.channel = false := by
        obtain ⟨map, hmap, _, _, henc⟩ := (mapClaim_iff source root).mp member
        rw [(encodeMapEntry_some henc).1]
        exact facts.tables.mapPlain map hmap
      have hlift : liftMsg cfg root 0 = root := by simp [liftMsg, hplain]
      exact ⟨0, le_rfl, castDeriv hlift.symm (.table hclaim),
        by rw [castDeriv_rows]; rfl, by rw [castDeriv_height]; rfl⟩
  | 0, _, .node _ _ _ _ _, hle, _ => by
      simp [Derivation.height] at hle
  | H + 1, _, .node chip row lookup valid children, hle, hbh => by
      have hchip : chip ∈ source.chips := List.mem_of_find?_eq_some lookup
      have hname : chip.name = row.chip := System.findChip_name lookup
      have hchH : children.height ≤ H := by
        simp only [Derivation.height] at hle; omega
      have hchBits : children.height < 2 ^ cfg.bits := by
        simp only [Derivation.height] at hbh; omega
      set pairs := chip.sends.zip (cfg.plan chip.name).slots
      have hpFst : pairs.map Prod.fst = chip.sends := map_fst_zip_eq (facts.length chip hchip)
      have hpremEq : chip.premises row = (pairs.map Prod.fst).filterMap (enabled row.assignment) := by
        rw [hpFst]; rfl
      set chCast := castDerivs hpremEq children
      have hchCastRows : chCast.rows = children.rows := castDerivs_rows hpremEq children
      have hchCastH : chCast.height = children.height := castDerivs_height hpremEq children
      obtain ⟨childDepth, hcdLe, hmainBuild⟩ :=
        peelForest row.assignment H
          (fun {m} t ht1 ht2 => derivation_complete_aux facts honest H t ht1 ht2)
          pairs chCast (hchCastH.symm ▸ hchH) (hchCastH.symm ▸ Nat.le_of_lt hchBits)
      set maxIntra := maxIntraDepth pairs childDepth
      have hmaxLe : maxIntra ≤ children.height := by
        apply maxIntraDepth_le
        intro i hi hon
        exact hchCastH ▸ hcdLe i hi hon
      have hmaxLt : maxIntra < 2 ^ cfg.bits := Nat.lt_of_le_of_lt hmaxLe hchBits
      set dCaller : Nat := if (cfg.plan chip.name).recursive then maxIntra + 1 else 0
      have hdLe : dCaller ≤ (Derivation.node chip row lookup valid children).height := by
        simp only [dCaller, Derivation.height]
        split <;> omega
      let prefixVals : List F :=
        if (cfg.plan chip.name).recursive then row.values ++ [(dCaller : F)] else row.values
      let extraVals : List F := slotValues cfg.limbs maxIntra row.assignment pairs childDepth
      let row' : Row F := ⟨chip.name, prefixVals ++ extraVals⟩
      have hrowLen : row.values.length = chip.numVars := valid.2.1
      have hprefLen : prefixVals.length = (cfg.plan chip.name).base chip := by
        unfold prefixVals ChipPlan.base
        split <;> simp [hrowLen]
      have hlen' : row'.values.length = (compileChip cfg.limbs (cfg.plan chip.name) chip).numVars := by
        simp only [row', List.length_append, hprefLen, compileChip]
        exact slotValues_length cfg.limbs maxIntra row.assignment pairs childDepth _
      have hagree : ∀ v < chip.numVars, row'.assignment v = row.assignment v := by
        intro v hv
        have hv1 : v < prefixVals.length := by
          rw [hprefLen]; unfold ChipPlan.base; split <;> omega
        have h1 : row'.assignment v = (Scalar.Circuit.Row.mk chip.name prefixVals).assignment v :=
          row_assignment_append_left hv1
        rw [h1]
        unfold prefixVals
        split
        · have hv2 : v < row.values.length := by omega
          simpa [Row.assignment, Scalar.Circuit.Row.assignment] using
            (row_assignment_append_left (name := chip.name) (xs := row.values) (ys := [(dCaller : F)]) hv2)
        · rfl
      have hdepthCol : (cfg.plan chip.name).recursive = true → row'.assignment chip.numVars = (dCaller : F) := by
        intro hrec
        have hltPref : chip.numVars < prefixVals.length := by
          rw [hprefLen]; simp [ChipPlan.base, hrec]
        have h1 : row'.assignment chip.numVars = (Scalar.Circuit.Row.mk chip.name prefixVals).assignment chip.numVars :=
          row_assignment_append_left hltPref
        rw [h1]
        simp only [prefixVals, hrec, ↓reduceIte]
        have := row_assignment_append_right (name := chip.name) (xs := row.values)
          (ys := [(dCaller : F)]) (k := 0) (by simp)
        simpa [hrowLen] using this
      have hvals : ∀ (k : Nat) (hk : k < extraVals.length),
          row'.assignment ((cfg.plan chip.name).base chip + k) = extraVals[k]'hk := by
        intro k hk
        rw [← hprefLen]
        exact row_assignment_append_right hk
      have hdepthUse : ∀ pair ∈ pairs,
          (pair.2 = .exact ∨ pair.2 = .gap) → (cfg.plan chip.name).recursive = true :=
        fun pair hpair hk => (slot_intra_recursive facts hchip hpair hk).1
      have hwf' : (compileChip cfg.limbs (cfg.plan chip.name) chip).wellFormed = true :=
        compileChip_wellFormed cfg.limbs (cfg.plan chip.name) chip (facts.formed chip hchip) hdepthUse
      have hkinds : ∀ p ∈ pairs, (p.2 = .plain ↔ cfg.recursive p.1.channel = false) :=
        fun p hp => slot_recursive_iff facts hchip hp
      have hliftValid := compileChip_lift cfg chip (facts.formed chip hchip) hkinds
        (facts.length chip hchip) rom row.assignment row'.assignment (fun v hv => (hagree v hv).symm)
      have hvalid' : (compileChip cfg.limbs (cfg.plan chip.name) chip).ValidRow rom row' := by
        have hvA : (compileChip cfg.limbs (cfg.plan chip.name) chip).ValidAssignment rom row'.assignment :=
          hliftValid.1.mpr ⟨valid.2.2.1, valid.2.2.2⟩
        exact ⟨hwf', hlen', hvA.1, hvA.2⟩
      have hlookup' : (system cfg source).findChip? row'.chip =
          some (compileChip cfg.limbs (cfg.plan chip.name) chip) := by
        rw [findChip_system]
        have hfind : source.findChip? chip.name = some chip := by rw [hname]; exact lookup
        simp [row', hfind]
      have hsendAgree : ∀ p ∈ pairs,
          p.1.enable.denote row'.assignment = p.1.enable.denote row.assignment ∧
          (p.1.enable.denote row.assignment = 1 →
            p.1.message row'.assignment = p.1.message row.assignment) := by
        intro p hp
        have hform := facts.formed chip hchip
        simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hform
        have hsIn := hform.1.2 p.1 (List.of_mem_zip hp).1
        have ha := send_agree_of_inBounds hagree hsIn
        exact ⟨ha.1, fun _ => ha.2⟩
      obtain ⟨liftedMain, hlmRows, hlmH⟩ := hmainBuild ((cfg.plan chip.name).base chip) dCaller maxIntra
        row'.assignment chip.numVars
        (fun p hp hk => by simp [dCaller, hdepthUse p hp hk])
        (fun p hp hk => hdepthCol (hdepthUse p hp hk))
        hsendAgree hkinds
        (fun i hi hon hex => (maxIntraDepth_eq_of_unique pairs childDepth i hi hon (Or.inl hex)
          (fun j hj hne hkj => honest chip hchip row.assignment valid.2.2.1 i j hi hj hne.symm hex hon hkj)).symm)
        (fun i hi hon hgap => le_maxIntraDepth pairs childDepth i hi hon (Or.inr hgap))
        hmaxLt hvals
      obtain ⟨liftedRange, hlrRows, hlrH⟩ := rangeSends_derivations facts maxIntra
        row.assignment row'.assignment ((cfg.plan chip.name).base chip) pairs childDepth
        (fun p hp => (hsendAgree p hp).1) hvals
      obtain ⟨children', hch'Rows, hch'H⟩ := append_derivations_metrics liftedMain liftedRange
      have hprem' : (compileChip cfg.limbs (cfg.plan chip.name) chip).premises row' =
          (mainSends cfg.limbs (.var chip.numVars) ((cfg.plan chip.name).base chip) pairs).filterMap
              (enabled row'.assignment) ++
            (rangeSends cfg.limbs ((cfg.plan chip.name).base chip) pairs).filterMap
              (enabled row'.assignment) :=
        compileChip_premises cfg.limbs (cfg.plan chip.name) chip row'
      have hrecv' : (compileChip cfg.limbs (cfg.plan chip.name) chip).receive row' =
          liftMsg cfg (chip.receive row) dCaller := by
        rw [compileChip_receive]
        have hchipRecv : chip.receive row' = chip.receive row := by
          have hsame := chip.agree (a := row.assignment) (b := row'.assignment)
            (fun id hmem => (hagree id (chip.wellFormed_variables (facts.formed chip hchip) id hmem)).symm) rom
          exact hsame.2.1.symm
        have hargsEq : chip.inputs.map (WireValue.map row'.assignment) =
            chip.inputs.map (WireValue.map row.assignment) := congrArg Message.args hchipRecv
        have hresEq : chip.output.map (ArithExpr.denote row'.assignment) =
            chip.output.map (ArithExpr.denote row.assignment) := congrArg Message.result hchipRecv
        unfold liftMsg
        by_cases hrec : (cfg.plan chip.name).recursive = true
        · have hrecC : cfg.recursive chip.name = true := hrec
          simp only [hrec, hrecC, ↓reduceIte, hdepthCol hrec, Chip.receive, hargsEq, hresEq]
        · have hrecC : cfg.recursive chip.name = false := by
            cases hr : cfg.recursive chip.name
            · rfl
            · exact absurd hr hrec
          simp only [hrec, hrecC, ↓reduceIte, Bool.false_eq_true, Chip.receive, hargsEq, hresEq]
      let nodeTree : Derivation (system cfg source) rom
          ((compileChip cfg.limbs (cfg.plan chip.name) chip).receive row') :=
        Derivation.node (compileChip cfg.limbs (cfg.plan chip.name) chip)
          row' hlookup' hvalid' (castDerivs hprem'.symm children')
      refine ⟨dCaller, hdLe, castDeriv hrecv' nodeTree, ?_, ?_⟩
      · rw [castDeriv_rows]
        simp only [nodeTree, Derivation.rows, List.length_cons, castDerivs_rows, hch'Rows,
          hlrRows, add_zero, hlmRows, hchCastRows]
      · rw [castDeriv_height]
        simp only [nodeTree, Derivation.height, castDerivs_height, hch'H, hlrH, Nat.max_zero,
          hlmH, hchCastH]

/-- **Headline Forward Completeness Through `Optimized.Depth` (Structural / Exempt-SCC General, `S7-03`):**
For any `Depth.Structural.Facts cfg source` (covering both `Depth.Certified` and
`Physical.Prepared.DepthCertified`), any honest `.exact`-slot configuration `ExactHonest cfg source`,
and any finite derivation `tree : Derivation source rom root` within the derivation-height budget
`tree.height ≤ 2 ^ cfg.bits`:
constructs a closed finite derivation `tree'` in `Depth.system cfg source` of
`root' := liftMsg cfg root d` (`d ≤ tree.height`) satisfying:
- `Depth.erase cfg root' = root`,
- `tree'.rows.length = tree.rows.length` (exact logical row count preservation), and
- `tree'.height = tree.height`. -/
theorem derivation_complete_structural {cfg : Config} {source : System F} {rom : WireROM F}
    (facts : Structural.Facts cfg source) (honest : ExactHonest cfg source)
    {root : Message F} (tree : Derivation source rom root)
    (hheight : tree.height ≤ 2 ^ cfg.bits) :
    ∃ d : Nat, d ≤ tree.height ∧
      ∃ tree' : Derivation (system cfg source) rom (liftMsg cfg root d),
        tree'.rows.length = tree.rows.length ∧ tree'.height = tree.height :=
  derivation_complete_aux facts honest tree.height tree le_rfl hheight

/-- Specialization of `derivation_complete_structural` to `Depth.Certified cfg source`
(when exempt SCCs carry no depth words). -/
theorem derivation_complete {cfg : Config} {source : System F} {rom : WireROM F}
    (certified : Certified cfg source)
    (noExempt : ∀ name ∈ cfg.structural, cfg.recursive name = false)
    (honest : ExactHonest cfg source)
    {root : Message F} (tree : Derivation source rom root)
    (hheight : tree.height ≤ 2 ^ cfg.bits) :
    ∃ d : Nat, d ≤ tree.height ∧
      ∃ tree' : Derivation (system cfg source) rom (liftMsg cfg root d),
        tree'.rows.length = tree.rows.length ∧ tree'.height = tree.height :=
  derivation_complete_structural (certified.facts.toStructural noExempt) honest tree hheight

/-- Existential `DerivesBounded` forward completeness through `Depth.system`. -/
theorem derivesBounded_complete_structural {cfg : Config} {source : System F} {rom : WireROM F}
    (facts : Structural.Facts cfg source) (honest : ExactHonest cfg source)
    {bound : Nat} {root : Message F}
    (derived : DerivesBounded source rom bound root)
    (hbudget : bound ≤ 2 ^ cfg.bits) :
    ∃ root' : Message F,
      erase cfg root' = root ∧
      root'.channel = root.channel ∧
      DerivesBounded (system cfg source) rom bound root' := by
  obtain ⟨tree, hle⟩ := derived
  obtain ⟨d, _, tree', _, hH⟩ :=
    derivation_complete_structural facts honest tree (hle.trans hbudget)
  exact ⟨liftMsg cfg root d, erase_liftMsg cfg root d, liftMsg_channel cfg root d,
    ⟨tree', hH.symm ▸ hle⟩⟩

/-! ## 6. Bounded-Row Memo-Checker Forward Completeness Over `Depth.system` -/

private def collectDepthRules {sys : System F} {rom : WireROM F} :
    {m : Message F} → Derivation sys rom m → List (RuleInstance sys rom)
  | _, .node chip row lookup valid children => .node chip row lookup valid :: collectDepthForest children
  | _, .table _ => []
where
  collectDepthForest {ms : List (Message F)} :
      Derivations sys rom ms → List (RuleInstance sys rom)
    | .nil => []
    | .cons hd tl => collectDepthRules hd ++ collectDepthForest tl

private theorem collectDepthRules_length {sys : System F} {rom : WireROM F}
    {m : Message F} (t : Derivation sys rom m) :
    (collectDepthRules t).length = t.rows.length := by
  induction t using Derivation.rec
    (motive_2 := fun ms ts => (collectDepthRules.collectDepthForest ts).length = ts.rows.length) with
  | node _ _ _ _ _ ih => simp [collectDepthRules, Derivation.rows, ih]
  | table _ => rfl
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [collectDepthRules.collectDepthForest, Derivations.rows, ih1, ih2]

private theorem collectDepthRules_closed {sys : System F} {rom : WireROM F}
    {m : Message F} (t : Derivation sys rom m) :
    (¬ sys.MapClaim m → ∃ r ∈ collectDepthRules t, r.conclusion = m) ∧
    (∀ r ∈ collectDepthRules t, ∀ q ∈ r.premises, ¬ sys.MapClaim q →
      ∃ r' ∈ collectDepthRules t, r'.conclusion = q) := by
  induction t using Derivation.rec
    (motive_2 := fun ms ts =>
      (∀ q ∈ ms, ¬ sys.MapClaim q → ∃ r ∈ collectDepthRules.collectDepthForest ts, r.conclusion = q) ∧
      (∀ r ∈ collectDepthRules.collectDepthForest ts, ∀ q ∈ r.premises, ¬ sys.MapClaim q →
        ∃ r' ∈ collectDepthRules.collectDepthForest ts, r'.conclusion = q)) with
  | table member =>
      exact ⟨fun h => absurd member h, fun _ h => by cases h⟩
  | node chip row lookup valid children ih =>
      refine ⟨fun _ => ⟨.node chip row lookup valid, List.mem_cons_self, rfl⟩, ?_⟩
      intro r hr q hq hns
      rcases List.mem_cons.mp hr with rfl | hrTail
      · obtain ⟨r', hr', hconc⟩ := ih.1 q hq hns
        exact ⟨r', List.mem_cons_of_mem _ hr', hconc⟩
      · obtain ⟨r', hr', hconc⟩ := ih.2 r hrTail q hq hns
        exact ⟨r', List.mem_cons_of_mem _ hr', hconc⟩
  | nil =>
      exact ⟨fun _ h _ => (by cases h), fun _ h _ _ _ => (by cases h)⟩
  | cons _ _ ih1 ih2 =>
      refine ⟨?_, ?_⟩
      · intro q hq hns
        rcases List.mem_cons.mp hq with rfl | hqT
        · obtain ⟨r, hr, hc⟩ := ih1.1 hns
          exact ⟨r, List.mem_append_left _ hr, hc⟩
        · obtain ⟨r, hr, hc⟩ := ih2.1 q hqT hns
          exact ⟨r, List.mem_append_right _ hr, hc⟩
      · intro r hr q hq hns
        rcases List.mem_append.mp hr with h1 | h2
        · obtain ⟨r', hr', hc⟩ := ih1.2 r h1 q hq hns
          exact ⟨r', List.mem_append_left _ hr', hc⟩
        · obtain ⟨r', hr', hc⟩ := ih2.2 r h2 q hq hns
          exact ⟨r', List.mem_append_right _ hr', hc⟩

private theorem checkMemo_of_derivation_bounded {sys : System F} {rom : WireROM F}
    {root : Message F} (tree : Derivation sys rom root)
    (hctx : sys.checkContext rom root = .ok ()) :
    ∃ wrows : List (WeightedRow F),
      wrows.length ≤ tree.rows.length ∧
      (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
      sys.checkMemo rom root wrows = .ok () := by
  let rules := collectDepthRules tree
  let rows := RuleInstance.chipRows rules
  let claims := RuleInstance.chipClaims rules
  let demands := Balance.required (fun c => decide (sys.MapClaim c)) root claims
  have hrowsLen : rows.length ≤ rules.length := by
    suffices ∀ rs : List (RuleInstance sys rom), (RuleInstance.chipRows rs).length ≤ rs.length from
      this rules
    intro rs
    induction rs with
    | nil => exact le_rfl
    | cons r rest ih => cases r <;> simp [RuleInstance.chipRows] <;> omega
  have hcovered : ∀ claim ∈ demands, ∃ provider ∈ claims, provider.1 = claim := by
    intro claim hmem
    obtain ⟨hused, hns⟩ := List.mem_filter.mp hmem
    have hns' : ¬ sys.MapClaim claim := by simpa using hns
    have hex : ∃ r ∈ rules, r.conclusion = claim := by
      rcases List.mem_cons.mp hused with rfl | hprem
      · exact (collectDepthRules_closed tree).1 hns'
      · obtain ⟨cl, hcl, hq⟩ := List.mem_flatMap.mp hprem
        obtain ⟨r, hr, rfl⟩ := RuleInstance.chipClaims_origin hcl
        exact (collectDepthRules_closed tree).2 r hr claim hq hns'
    obtain ⟨r, hr, hc⟩ := hex
    exact ⟨r.claims, RuleInstance.dynamic_mem_chipClaims hr (hc ▸ hns'), hc⟩
  have hinsp := RuleInstance.inspect_chipRows rules
  have hweigh : ∀ (rs : List (Row F)) (cls : List (RuleClaims (Message F))) (ds : List (Message F)),
      sys.inspectRows rom rs = .ok cls →
      ∃ wrs : List (WeightedRow F),
        wrs.length = rs.length ∧
        (∀ w ∈ wrs, 0 ≤ w.multiplicity) ∧
        sys.inspectWeightedRows rom wrs = .ok (Balance.weigh ds cls) := by
    intro rs cls ds hins
    have hrel := mapM_ok_iff.mp hins
    clear hins
    induction hrel generalizing ds with
    | nil => exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
    | @cons row cl rs' cls' head _ ih =>
        obtain ⟨wrs', hlen', hnn', hins'⟩ := ih (ds.filter fun c => decide (c ≠ cl.1))
        refine ⟨⟨row, Accumulator.value (Accumulator.requires ds) cl.1⟩ :: wrs', by simp [hlen'], ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · simp only [Accumulator.value_requires]
            exact Int.natCast_nonneg _
          · exact hnn' w hw'
        · apply mapM_ok_iff.mpr
          apply List.Forall₂.cons
          · simp [head, bind, Except.bind, pure, Except.pure]
          · exact mapM_ok_iff.mp hins'
  obtain ⟨wrows, hwLen, hnn, hwInsp⟩ := hweigh rows claims demands hinsp
  refine ⟨wrows, ?_, hnn, ?_⟩
  · rw [hwLen, ← collectDepthRules_length tree]
    exact hrowsLen
  · exact System.checkMemo_iff.mpr ⟨hctx, Balance.weigh demands claims, hwInsp,
      Balance.weigh_balanced hcovered⟩

/-- **Memo-Checker Forward Completeness Over `Depth.system` (`S7-03`):**
Given `tree : Derivation source rom root` with `tree.height ≤ 2 ^ cfg.bits` and logical
row count `tree.rows.length ≤ N`, constructs weighted rows `wrows` with
`wrows.length ≤ N` (and non-negative multiplicities) accepted by
`(Depth.system cfg source).checkMemo rom (liftMsg cfg root d) wrows = .ok ()`. -/
theorem checkMemo_complete_structural {cfg : Config} {source : System F} {rom : WireROM F}
    (wf : source.WellFormed) (facts : Structural.Facts cfg source) (honest : ExactHonest cfg source)
    {root : Message F} (hrootWf : root.WellFormed source.enums)
    (hrootPub : root.PublicArguments source.enums) (hromValid : rom.Valid)
    (tree : Derivation source rom root) (hheight : tree.height ≤ 2 ^ cfg.bits) :
    ∃ d : Nat, d ≤ tree.height ∧
      ∃ wrows : List (WeightedRow F),
        wrows.length ≤ tree.rows.length ∧
        (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
        (system cfg source).checkMemo rom (liftMsg cfg root d) wrows = .ok () := by
  obtain ⟨d, hdLe, tree', hrowsEq, _⟩ :=
    derivation_complete_structural facts honest tree hheight
  have hctx : (system cfg source).checkContext rom (liftMsg cfg root d) = .ok () :=
    System.checkContext_iff.mpr
      ⟨liftMsg_wellFormed cfg source.enums d hrootWf,
       liftMsg_publicArguments cfg source.enums d hrootPub,
       hromValid,
       system_wellFormed wf facts⟩
  obtain ⟨wrows, hlen, hnn, hchk⟩ := checkMemo_of_derivation_bounded tree' hctx
  exact ⟨d, hdLe, wrows, hrowsEq ▸ hlen, hnn, hchk⟩

end Aiur.Optimized.Depth

/-! ## 7. Axiom Pins -/

section DepthCompletenessAxioms

/-- info: 'Aiur.Optimized.Depth.system_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.system_wellFormed

/-- info: 'Aiur.Optimized.Depth.rangeMessage_mapClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.rangeMessage_mapClaim

/-- info: 'Aiur.Optimized.Depth.derivation_complete_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derivation_complete_structural

/-- info: 'Aiur.Optimized.Depth.derivation_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derivation_complete

/-- info: 'Aiur.Optimized.Depth.checkMemo_complete_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.checkMemo_complete_structural

end DepthCompletenessAxioms

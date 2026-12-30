import Aiur.Optimized.Depth.Soundness
import Aiur.Optimized.Depth.StructuralGraph
import Aiur.Optimized.Depth.StructuralEndToEnd
import Aiur.Memory.WidthBridge
import Aiur.Circuit.CheckerContext

/-!
# Forward completeness of the depth pass (`S7-03` link 2)

Every finite `Circuit.Derivation` tree in a certified `source` system lifts constructively to a
finite `Circuit.Derivation` tree in `Depth.system cfg source` of the exact same height and exact
same row count (every added limb range check is discharged directly by a static `MapClaim` leaf):

* `Depth.liftMessage cfg d m`: appends `⟨.field, [(d : F)]⟩` to `m.args` when `cfg.recursive m.channel`,
  otherwise leaves `m` unchanged. `Depth.erase_liftMessage` shows `Depth.erase cfg (liftMessage cfg d m) = m`.
* `Depth.LiftFacts cfg source`: the minimal certificate subset required by forward completeness,
  extracted uniformly from both `Depth.Certified cfg source` and `Depth.Structural.certify cfg source = true`
  (and hence from `Physical.Prepared.DepthCertified`).
* `Depth.sccHeight cfg tree` / `Depth.maxSccHeight cfg tree`: intra-SCC call height of `tree` (bounded
  always by `tree.height`).
* `Depth.gapLimbs widths gap`: mixed-radix limb decomposition satisfying `gapExpr_denote_of_limbs`
  and `LiftFacts.rangeMapClaim`.
* `Depth.liftDerivation`: constructive height- and row-count-preserving tree lifting under
  `GapBudget cfg tree` (automatically discharged by `maxSccHeight cfg tree ≤ 2 ^ cfg.bits`,
  `tree.height ≤ 2 ^ cfg.bits`, or `NoGapSlots cfg source`) and `ExactSlotsBalanced cfg tree`
  (automatically discharged by `ExactExclusive cfg source rom`, `SingleIntraExact cfg source`,
  or `NoExactSlots cfg source`).
* `Depth.system_checkContext`: lifts `source.checkContext rom root = .ok ()` to
  `(Depth.system cfg source).checkContext rom (liftMessage cfg d root) = .ok ()`.
* `Physical.Prepared.depth_derives_complete` / `Physical.Prepared.depth_checkMemo_complete`:
  end-to-end forward completeness from `ROM.ofHeap` derivations over `GenericArtifact` through
  erasure, deduplication, and the certified depth pass (`Physical.Prepared.DepthCertified`).
-/

namespace Aiur.Optimized.Depth

open Circuit

variable {F : Type}

/-! ## Lifting messages -/

/-- Append the chosen depth word `d` to calls targeting recursive chips; leave non-recursive calls
and fixed map claims unchanged. -/
def liftMessage [Field F] (cfg : Config) (d : Nat) (m : Message F) : Message F :=
  if cfg.recursive m.channel then
    ⟨m.channel, m.args ++ [⟨.field, [(d : F)]⟩], m.result⟩
  else m

section LiftMessageFacts

variable [Field F]

@[simp] theorem liftMessage_channel (cfg : Config) (d : Nat) (m : Message F) :
    (liftMessage cfg d m).channel = m.channel := by
  unfold liftMessage
  split <;> rfl

theorem liftMessage_plain (cfg : Config) (d : Nat) {m : Message F}
    (plain : cfg.recursive m.channel = false) :
    liftMessage cfg d m = m := by
  simp [liftMessage, plain]

theorem liftMessage_recursive (cfg : Config) (d : Nat) {m : Message F}
    (rec : cfg.recursive m.channel = true) :
    liftMessage cfg d m = ⟨m.channel, m.args ++ [⟨.field, [(d : F)]⟩], m.result⟩ := by
  simp [liftMessage, rec]

theorem erase_liftMessage (cfg : Config) (d : Nat) (m : Message F) :
    erase cfg (liftMessage cfg d m) = m := by
  cases h : cfg.recursive m.channel with
  | false =>
      simp [liftMessage, erase, h]
  | true =>
      simp [liftMessage, erase, h]

theorem depthWord_liftMessage (cfg : Config) (d : Nat) {m : Message F}
    (rec : cfg.recursive m.channel = true) :
    depthWord (liftMessage cfg d m) = (d : F) := by
  simp [liftMessage, depthWord, rec]

/-- Lift a list of messages pairwise with their corresponding depth values. -/
def liftMessages (cfg : Config) : List (Message F) → List Nat → List (Message F)
  | [], _ => []
  | _, [] => []
  | m :: ms, d :: ds => liftMessage cfg d m :: liftMessages cfg ms ds

end LiftMessageFacts

/-! ## Unified certificate facts -/

section CertificateFacts

variable [Field F] [DecidableEq F] {cfg : Config} {source : System F}

/-- The exact subset of depth-certificate facts needed for forward completeness, chip
well-formedness, `checkContext` lifting, and static range claims. Satisfied by both
`Depth.Certified` and `Depth.Structural.certify` (hence `Physical.Prepared.DepthCertified`). -/
structure LiftFacts (cfg : Config) (source : System F) : Prop where
  nodup : cfg.names.Nodup
  chipName : ∀ chip ∈ source.chips, chip.name ∉ cfg.names
  mapInput : ∀ map ∈ source.maps, map.input ∉ cfg.names
  mapOutput : ∀ map ∈ source.maps, map.output ∉ cfg.names
  mapPlain : ∀ map ∈ source.maps, cfg.recursive map.name = false
  tableName : ∀ table ∈ source.tables, table.name ∉ cfg.names
  formed : ∀ chip ∈ source.chips, chip.wellFormed = true
  length : ∀ chip ∈ source.chips, (cfg.plan chip.name).slots.length = chip.sends.length
  slotPlain : ∀ chip ∈ source.chips, ∀ pair ∈ chip.sends.zip (cfg.plan chip.name).slots,
    pair.2 = .plain ↔ cfg.recursive pair.1.channel = false
  slotIntra : ∀ chip ∈ source.chips, ∀ pair ∈ chip.sends.zip (cfg.plan chip.name).slots,
    pair.2 = .exact ∨ pair.2 = .gap →
      cfg.recursive chip.name = true ∧ cfg.recursive pair.1.channel = true ∧
        cfg.rank pair.1.channel = cfg.rank chip.name

omit [Field F] [DecidableEq F] in
private theorem slotIntra_of_slotOK {caller : String} {send : Send F} {kind : SlotKind}
    (ok : slotOK cfg source caller send kind = true)
    (intra : kind = .exact ∨ kind = .gap) :
    cfg.recursive caller = true ∧ cfg.recursive send.channel = true ∧
      cfg.rank send.channel = cfg.rank caller := by
  unfold slotOK at ok
  cases hfind : source.findChip? send.channel with
  | none =>
      simp only [hfind, decide_eq_true_eq] at ok
      rcases intra with rfl | rfl <;> cases ok.1
  | some _ =>
      simp only [hfind] at ok
      rcases intra with rfl | rfl <;> simpa using ok

theorem Facts.toLiftFacts (facts : Facts cfg source) : LiftFacts cfg source where
  nodup := facts.nodup
  chipName := facts.chipName
  mapInput := facts.mapInput
  mapOutput := facts.mapOutput
  mapPlain := facts.mapPlain
  tableName := facts.tableName
  formed := facts.formed
  length := facts.length
  slotPlain := fun chip hchip pair hpair => (slot_spec (facts.slot chip hchip pair hpair)).1
  slotIntra := fun chip hchip pair hpair intra =>
    slotIntra_of_slotOK (facts.slot chip hchip pair hpair) intra

theorem Certified.liftFacts (certified : Certified cfg source) : LiftFacts cfg source :=
  certified.facts.toLiftFacts

theorem Structural.Facts.toLiftFacts (facts : Structural.Facts cfg source) :
    LiftFacts cfg source where
  nodup := facts.tables.nodup
  chipName := facts.chipName
  mapInput := facts.tables.mapInput
  mapOutput := facts.tables.mapOutput
  mapPlain := facts.tables.mapPlain
  tableName := facts.tables.tableName
  formed := facts.formed
  length := facts.length
  slotPlain := fun chip hchip pair hpair =>
    (Structural.slot_spec (facts.slot chip hchip pair hpair)).1
  slotIntra := fun chip hchip pair hpair intra => by
    have ok := facts.slot chip hchip pair hpair
    unfold Structural.slotOK at ok
    rcases Bool.or_eq_true_iff.mp ok with ok | bad
    · exact slotIntra_of_slotOK ok intra
    · rcases intra with h | h <;>
        (simp only [h, Bool.and_eq_true] at bad; exact absurd bad.1.1.1.1.1 (by decide))

theorem Structural.certify_liftFacts (certified : Structural.certify cfg source = true) :
    LiftFacts cfg source :=
  (Structural.certify_facts certified).toLiftFacts

omit [DecidableEq F] in
private theorem findTable_system_outside {name : String} (outside : name ∉ cfg.names)
    (enums : Declarations) (maps maps' : List MapDecl) :
    ({ functions := [], enums, tables := source.tables ++ cfg.limbs.dedup.flatMap rangeTables,
        maps } : Program F).findTable? name =
      ({ functions := [], enums, tables := source.tables, maps := maps' } : Program F).findTable? name := by
  simp only [Program.findTable?, List.find?_append]
  have absent : (cfg.limbs.dedup.flatMap rangeTables : List (Table F)).find? (·.name == name) = none := by
    apply List.find?_eq_none.mpr
    intro table member same
    obtain ⟨width, inside, member⟩ := List.mem_flatMap.mp member
    apply outside
    rw [← beq_iff_eq.mp same]
    apply List.mem_flatMap.mpr ⟨width, inside, ?_⟩
    simp only [rangeTables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [rangeInputTable, rangeUnitTable, rangeNames]
  rw [absent, Option.or_none]

/-- Every source fixed-map claim remains a fixed-map claim of `Depth.system cfg source`. -/
theorem LiftFacts.source_mapClaim (facts : LiftFacts cfg source) {message : Message F}
    (claim : source.MapClaim message) : (system cfg source).MapClaim message := by
  rw [mapClaim_iff] at claim ⊢
  obtain ⟨map, member, entry, entryMember, encoded⟩ := claim
  refine ⟨map, List.mem_append_left _ member, entry, ?_, encoded⟩
  have hEntries :
      ({ functions := [], enums := source.enums,
          tables := source.tables ++ cfg.limbs.dedup.flatMap rangeTables,
          maps := source.maps ++ cfg.limbs.dedup.map rangeDecl } : Program F).mapEntries map =
        ({ functions := [], enums := source.enums, tables := source.tables,
            maps := source.maps } : Program F).mapEntries map := by
    simp only [Program.mapEntries, Program.mapRows,
      findTable_system_outside (facts.mapInput map member) source.enums _ source.maps,
      findTable_system_outside (facts.mapOutput map member) source.enums _ source.maps]
  simpa only [system, hEntries] using entryMember

/-- Every source fixed-map claim targets a non-recursive channel. -/
theorem LiftFacts.mapClaim_plain (facts : LiftFacts cfg source) {message : Message F}
    (claim : source.MapClaim message) : cfg.recursive message.channel = false := by
  obtain ⟨map, member, _, _, encoded⟩ := (mapClaim_iff source message).mp claim
  rw [(encodeMapEntry_some encoded).1]
  exact facts.mapPlain map member

omit [DecidableEq F] in
private theorem encode_unit (decls : Declarations) :
    (Constant.toValue (.tuple [] : Constant F)).encode decls = some unitWire := by
  have hlay : decls.layout (.tuple []) = .ok (.tuple []) := Declarations.layout_tuple .nil
  simp [show (Constant.toValue : Constant F → Value F F) = Value.mapAddress Empty.elim from rfl,
    Value.mapAddress, Value.encode, Value.wellFormed, Value.type, hlay, Except.toOption,
    Layout.encode, Layout.encodeList, unitWire]

omit [DecidableEq F] in
private theorem rangeTables_names_nodup :
    ∀ {widths : List Nat}, (widths.flatMap rangeNames).Nodup →
      ((widths.flatMap (rangeTables (F := F))).map Table.name).Nodup
  | [], _ => by simp
  | w :: ws, hnodup => by
      simp only [List.flatMap_cons, List.map_append, List.nodup_append] at hnodup ⊢
      obtain ⟨hOwn, hRest, hDisj⟩ := hnodup
      have hSub : ∀ name ∈ ((ws.flatMap (rangeTables (F := F))).map Table.name),
          name ∈ ws.flatMap rangeNames := by
        intro name hmem
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨w', hw', ht'⟩ := List.mem_flatMap.mp ht
        refine List.mem_flatMap.mpr ⟨w', hw', ?_⟩
        simp only [rangeTables, List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl <;> simp [rangeInputTable, rangeUnitTable, rangeNames]
      simp only [rangeNames, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hOwn
      refine ⟨?_, rangeTables_names_nodup hRest, ?_⟩
      · simp [rangeTables, rangeInputTable, rangeUnitTable, hOwn.2.1]
      · intro a ha b hb
        have ha' : a ∈ rangeNames w := by
          simp only [rangeTables, rangeInputTable, rangeUnitTable, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp [rangeNames]
        exact hDisj a ha' b (hSub b hb)

omit [DecidableEq F] in
private theorem findTable_range_mem (facts : LiftFacts cfg source) {table : Table F}
    (htable : table ∈ cfg.limbs.dedup.flatMap (rangeTables (F := F)))
    (hname : table.name ∈ cfg.names) :
    (source.tables ++ cfg.limbs.dedup.flatMap (rangeTables (F := F))).find?
      (·.name == table.name) = some table := by
  rw [List.find?_append]
  have hNone : source.tables.find? (·.name == table.name) = none := by
    apply List.find?_eq_none.mpr
    intro t ht hEq
    exact facts.tableName t ht (by rw [beq_iff_eq.mp hEq]; exact hname)
  rw [hNone, Option.none_or]
  have hUnique : ((cfg.limbs.dedup.flatMap (rangeTables (F := F))).map Table.name).Nodup :=
    rangeTables_names_nodup facts.nodup
  simpa only [beq_eq_decide] using find_of_unique_key Table.name hUnique htable

/-- Every in-range natural number `n < 2 ^ width` for `width ∈ cfg.limbs` is a static `MapClaim`
of `Depth.system cfg source`. -/
theorem LiftFacts.rangeMapClaim (facts : LiftFacts cfg source) {width n : Nat}
    (inside : width ∈ cfg.limbs) (bound : n < 2 ^ width) :
    (system cfg source).MapClaim (rangeMessage width (n : F)) := by
  have dedupIn : width ∈ cfg.limbs.dedup := List.mem_dedup.mpr inside
  rw [mapClaim_iff]
  refine ⟨rangeDecl width,
    List.mem_append_right _ (List.mem_map.mpr ⟨width, dedupIn, rfl⟩),
    ⟨[.field (n : F)], .tuple []⟩, ?_, ?_⟩
  · rw [mapEntry_mem_iff]
    have hInMem : rangeInputTable (F := F) width ∈ cfg.limbs.dedup.flatMap rangeTables :=
      List.mem_flatMap.mpr ⟨width, dedupIn, by simp [rangeTables]⟩
    have hOutMem : rangeUnitTable (F := F) width ∈ cfg.limbs.dedup.flatMap rangeTables :=
      List.mem_flatMap.mpr ⟨width, dedupIn, by simp [rangeTables]⟩
    have hFindIn :
        (source.tables ++ cfg.limbs.dedup.flatMap (rangeTables (F := F))).find?
          (·.name == rangeInputs width) = some (rangeInputTable width) :=
      findTable_range_mem facts hInMem (mem_names inside (by simp [rangeInputTable, rangeNames]))
    have hFindOut :
        (source.tables ++ cfg.limbs.dedup.flatMap (rangeTables (F := F))).find?
          (·.name == rangeUnits width) = some (rangeUnitTable width) :=
      findTable_range_mem facts hOutMem (mem_names inside (by simp [rangeUnitTable, rangeNames]))
    simp only [system, Program.mapRows, Program.findTable?, rangeDecl, hFindIn, hFindOut]
    refine List.mem_iff_getElem.mpr ⟨n, by simp [rangeInputTable, rangeUnitTable, bound], ?_⟩
    simp [rangeInputTable, rangeUnitTable]
  · simp [encodeMapEntry, rangeDecl, encode_field, encode_unit, rangeMessage, bind, Option.bind,
      pure]

end CertificateFacts

/-! ## Chip well-formedness and `checkContext` lifting -/

section ContextLifting

variable [Field F] [DecidableEq F] {cfg : Config} {source : System F}

omit [Field F] [DecidableEq F] in
private theorem send_inBounds_mono {send : Send F} {before after : Nat}
    (increase : before ≤ after) (bound : send.inBounds before = true) :
    send.inBounds after = true := by
  simp only [Send.inBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at bound ⊢
  exact ⟨⟨fun x hx => lt_of_lt_of_le (bound.1.1 x hx) increase,
    Scalar.Circuit.ArithExpr.inBounds_mono increase bound.1.2⟩,
    fun expr member => Scalar.Circuit.ArithExpr.inBounds_mono increase (bound.2 expr member)⟩

omit [Field F] [DecidableEq F] in
theorem nextColumn_ge (limbs : List Nat) :
    ∀ (column : Nat) (pairs : List (Send F × SlotKind)), column ≤ nextColumn limbs column pairs
  | _, [] => le_refl _
  | column, (_, kind) :: rest =>
      le_trans (Nat.le_add_right column (kind.width limbs)) (nextColumn_ge limbs _ rest)

omit [DecidableEq F] in
private theorem gapExpr_inBounds :
    ∀ (limbs : List Nat) (column bound : Nat), column + limbs.length ≤ bound →
      (gapExpr (F := F) limbs column).inBounds bound = true
  | [], _, _, _ => rfl
  | _ :: limbs, column, bound, h => by
      have tail := gapExpr_inBounds limbs (column + 1) bound (by simp at h; omega)
      have here : column < bound := by simp at h; omega
      simp [gapExpr, Scalar.Circuit.ArithExpr.inBounds, tail, here]

omit [Field F] [DecidableEq F] in
private theorem limbChecks_inBounds :
    ∀ (limbs : List Nat) (column bound : Nat) (enable : ArithExpr F),
      column + limbs.length ≤ bound → enable.inBounds bound = true →
      ∀ s ∈ limbChecks limbs column enable, s.inBounds bound = true
  | [], _, _, _, _, _, s, hs => by simp [limbChecks] at hs
  | _ :: limbs, column, bound, enable, h, he, s, hs => by
      simp only [limbChecks, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have here : column < bound := by simp at h; omega
        simp [rangeSend, Send.inBounds, unitWire, he, Scalar.Circuit.ArithExpr.inBounds, here]
      · exact limbChecks_inBounds limbs (column + 1) bound enable (by simp at h; omega) he s hs

omit [DecidableEq F] in
private theorem extra_inBounds (limbs : List Nat) (numVars column bound : Nat) (kind : SlotKind)
    (depthIn : kind = .exact ∨ kind = .gap → numVars < bound)
    (columns : column + kind.width limbs ≤ bound) :
    ∀ word ∈ extra limbs (.var numVars : ArithExpr F) kind column, word.inBounds bound = true := by
  intro word hw
  cases kind with
  | plain => simp [extra] at hw
  | exact =>
      simp only [extra, Option.mem_def, Option.some.injEq] at hw
      subst hw
      have := depthIn (Or.inl rfl)
      simp [Scalar.Circuit.ArithExpr.inBounds, this]
  | gap =>
      simp only [extra, Option.mem_def, Option.some.injEq] at hw
      subst hw
      simp only [SlotKind.width] at columns
      have := depthIn (Or.inr rfl)
      have gap := gapExpr_inBounds (F := F) limbs column bound columns
      simp [Scalar.Circuit.ArithExpr.inBounds, this, gap]
  | external =>
      simp only [extra, Option.mem_def, Option.some.injEq] at hw
      subst hw
      simp only [SlotKind.width] at columns
      have here : column < bound := by omega
      simp [Scalar.Circuit.ArithExpr.inBounds, here]

omit [Field F] [DecidableEq F] in
private theorem extend_inBounds {send : Send F} {bound : Nat} {word : Option (ArithExpr F)}
    (h : send.inBounds bound = true) (hw : ∀ w ∈ word, w.inBounds bound = true) :
    (Send.extend send word).inBounds bound = true := by
  cases word with
  | none => exact h
  | some w =>
      simp only [Send.extend, Send.inBounds, Bool.and_eq_true, List.all_eq_true, List.flatMap_append,
        List.mem_append] at h ⊢
      refine ⟨h.1, ?_⟩
      rintro x (hx | hx)
      · exact h.2 x hx
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hx
        subst hx
        exact hw _ rfl

omit [DecidableEq F] in
private theorem sends_inBounds (limbs : List Nat) (numVars bound : Nat) :
    ∀ (column : Nat) (pairs : List (Send F × SlotKind)),
      nextColumn limbs column pairs ≤ bound →
      (∀ p ∈ pairs, p.1.inBounds bound = true) →
      (∀ p ∈ pairs, p.2 = .exact ∨ p.2 = .gap → numVars < bound) →
      (∀ s ∈ mainSends limbs (.var numVars : ArithExpr F) column pairs, s.inBounds bound = true) ∧
      (∀ s ∈ rangeSends (F := F) limbs column pairs, s.inBounds bound = true)
  | _, [], _, _, _ => by simp [mainSends, rangeSends]
  | column, (send, kind) :: rest, next, formed, depthIn => by
      have tail := sends_inBounds limbs numVars bound (column + kind.width limbs) rest
        (by simpa [nextColumn] using next) (fun p hp => formed p (by simp [hp]))
        (fun p hp => depthIn p (by simp [hp]))
      have here : column + kind.width limbs ≤ bound :=
        le_trans (nextColumn_ge limbs _ rest) (by simpa [nextColumn] using next)
      have sendIn := formed (send, kind) (by simp)
      constructor
      · intro s hs
        simp only [mainSends, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact extend_inBounds sendIn
            (extra_inBounds limbs numVars column bound kind (depthIn (send, kind) (by simp)) here)
        · exact tail.1 s hs
      · intro s hs
        simp only [rangeSends, List.mem_append] at hs
        rcases hs with hs | hs
        · split at hs
          · subst kind
            simp only [SlotKind.width] at here
            have enable : send.enable.inBounds bound = true := by
              simp only [Send.inBounds, Bool.and_eq_true] at sendIn
              exact sendIn.1.2
            exact limbChecks_inBounds limbs column bound send.enable here enable s hs
          · simp at hs
        · exact tail.2 s hs

omit [DecidableEq F] in
/-- Every compiled chip of a depth-certified (or structurally certified) system is well-formed. -/
theorem LiftFacts.compileChip_wellFormed (facts : LiftFacts cfg source) {chip : Chip F}
    (member : chip ∈ source.chips) :
    (compileChip cfg.limbs (cfg.plan chip.name) chip).wellFormed = true := by
  have formed := facts.formed chip member
  set plan := cfg.plan chip.name
  set pairs := chip.sends.zip plan.slots
  set bound := nextColumn cfg.limbs (plan.base chip) pairs
  have base : plan.base chip ≤ bound := nextColumn_ge _ _ _
  have grow : chip.numVars ≤ bound := le_trans (by unfold ChipPlan.base; split <;> omega) base
  simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at formed
  obtain ⟨⟨⟨⟨inputs, output⟩, constraints⟩, sends⟩, memory⟩ := formed
  have depthIn : ∀ p ∈ pairs, p.2 = .exact ∨ p.2 = .gap → chip.numVars < bound := by
    intro p hp kindIs
    have hrec : plan.recursive = true := (facts.slotIntra chip member p hp kindIs).1
    have : plan.base chip = chip.numVars + 1 := by simp [ChipPlan.base, hrec]
    omega
  have sendsIn := sends_inBounds cfg.limbs chip.numVars bound (plan.base chip) pairs le_rfl
    (fun p hp => send_inBounds_mono grow (sends p.1 (List.of_mem_zip hp).1)) depthIn
  simp only [compileChip, Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    refine decide_eq_true ?_
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    split at ha
    · rename_i hrec
      rcases List.mem_append.mp ha with ha | ha
      · exact lt_of_lt_of_le (inputs x (List.mem_flatMap.mpr ⟨a, ha, hxa⟩)) grow
      · have : plan.base chip = chip.numVars + 1 := by simp [ChipPlan.base, hrec]
        simp only [List.mem_singleton] at ha
        subst ha
        simp only [List.mem_singleton] at hxa
        subst hxa
        exact lt_of_lt_of_le (by omega : chip.numVars < plan.base chip) base
    · exact lt_of_lt_of_le (inputs x (List.mem_flatMap.mpr ⟨a, ha, hxa⟩)) grow
  · exact fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono grow (output x hx)
  · exact fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono grow (constraints x hx)
  · rintro s (hs | hs)
    · exact sendsIn.1 s hs
    · exact sendsIn.2 s hs
  · intro m hm
    have := memory m hm
    simp only [MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono grow this.1.1,
      Scalar.Circuit.ArithExpr.inBounds_mono grow this.1.2⟩,
      fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono grow (this.2 x hx)⟩

omit [DecidableEq F] in
theorem LiftFacts.system_wellFormed (facts : LiftFacts cfg source)
    (names : (source.chips.map Chip.name).Nodup) :
    (system cfg source).WellFormed := by
  refine ⟨?_, ?_⟩
  · simpa [system, List.map_map, Function.comp_def, compileChip] using names
  · intro c hc
    obtain ⟨chip, member, rfl⟩ := List.mem_map.mp hc
    exact facts.compileChip_wellFormed member

theorem system_wellFormed_of_certified (certified : Certified cfg source)
    (wf : source.WellFormed) : (system cfg source).WellFormed :=
  certified.liftFacts.system_wellFormed wf.1

theorem system_wellFormed_of_structural (certified : Structural.certify cfg source = true)
    (wf : source.WellFormed) : (system cfg source).WellFormed :=
  (Structural.certify_liftFacts certified).system_wellFormed wf.1

private theorem fieldWire_decode (decls : Declarations) (x : F) :
    (⟨.field, [x]⟩ : WireValue F).decode decls = some (.field x) := by
  simp [WireValue.decode, Declarations.layout_field, Except.toOption, Layout.decode,
    Value.hasType, Value.type]

private theorem field_pointerFree (decls : Declarations) :
    Ty.field.pointerFree decls = true := by
  simp [Ty.pointerFree, Declarations.layout_field, Layout.pointerFree]

/-- Lifting a message with any depth word preserves `Message.WellFormed`. -/
theorem liftMessage_wellFormed (cfg : Config) (d : Nat) (decls : Declarations) {root : Message F}
    (wf : root.WellFormed decls) :
    (liftMessage cfg d root).WellFormed decls := by
  unfold liftMessage
  split
  · refine ⟨?_, wf.2⟩
    intro arg harg
    rcases List.mem_append.mp harg with harg | harg
    · exact wf.1 arg harg
    · simp only [List.mem_singleton] at harg
      subst harg
      exact ⟨.field (d : F), fieldWire_decode decls (d : F)⟩
  · exact wf

omit [DecidableEq F] in
/-- Lifting a message with any depth word preserves `Message.PublicArguments`. -/
theorem liftMessage_publicArguments (cfg : Config) (d : Nat) (decls : Declarations)
    {root : Message F} (pub : root.PublicArguments decls) :
    (liftMessage cfg d root).PublicArguments decls := by
  unfold liftMessage
  split
  · intro arg harg
    rcases List.mem_append.mp harg with harg | harg
    · exact pub arg harg
    · simp only [List.mem_singleton] at harg
      subst harg
      exact field_pointerFree decls
  · exact pub

/-- `checkContext` lifts cleanly through `Depth.system cfg` for any `LiftFacts` (covering both
`Depth.Certified` and `Depth.Structural.certify`). -/
theorem LiftFacts.system_checkContext (facts : LiftFacts cfg source) {rom : WireROM F}
    {root : Message F} (d : Nat) (hctx : source.checkContext rom root = .ok ()) :
    (system cfg source).checkContext rom (liftMessage cfg d root) = .ok () := by
  obtain ⟨hWF, hPub, hRom, hSysWF⟩ := System.checkContext_iff.mp hctx
  exact System.checkContext_iff.mpr
    ⟨liftMessage_wellFormed cfg d source.enums hWF,
     liftMessage_publicArguments cfg d source.enums hPub,
     hRom,
     facts.system_wellFormed hSysWF.1⟩

/-- `checkContext` lifts through `Depth.system cfg` under `Depth.Certified`. -/
theorem system_checkContext (certified : Certified cfg source) {rom : WireROM F}
    {root : Message F} (d : Nat) (hctx : source.checkContext rom root = .ok ()) :
    (system cfg source).checkContext rom (liftMessage cfg d root) = .ok () :=
  certified.liftFacts.system_checkContext d hctx

/-- `checkContext` lifts through `Depth.system cfg` under `Depth.Structural.certify`. -/
theorem system_checkContext_of_structural (certified : Structural.certify cfg source = true)
    {rom : WireROM F} {root : Message F} (d : Nat)
    (hctx : source.checkContext rom root = .ok ()) :
    (system cfg source).checkContext rom (liftMessage cfg d root) = .ok () :=
  (Structural.certify_liftFacts certified).system_checkContext d hctx

end ContextLifting

/-! ## Mixed-radix limb decomposition -/

section GapLimbs

variable [Field F]

/-- Mixed-radix decomposition of `gap` into limbs with bit widths `widths` (low limb first). -/
def gapLimbs : List Nat → Nat → List Nat
  | [], _ => []
  | width :: widths, gap => (gap % 2 ^ width) :: gapLimbs widths (gap / 2 ^ width)

@[simp] theorem gapLimbs_length : ∀ (widths : List Nat) (gap : Nat),
    (gapLimbs widths gap).length = widths.length
  | [], _ => rfl
  | _ :: widths, gap => congrArg (· + 1) (gapLimbs_length widths (gap / 2 ^ _))

theorem gapLimbs_getD_lt : ∀ (widths : List Nat) (gap i : Nat) (hi : i < widths.length),
    (gapLimbs widths gap).getD i 0 < 2 ^ widths[i]
  | [], _, _, hi => by cases hi
  | width :: widths, gap, 0, _ => by
      simpa [gapLimbs] using Nat.mod_lt gap (Nat.two_pow_pos width)
  | width :: widths, gap, i + 1, hi => by
      simpa [gapLimbs] using gapLimbs_getD_lt widths (gap / 2 ^ width) i (Nat.lt_of_succ_lt_succ hi)

/-- Evaluating `gapExpr widths col` on an assignment storing `gapLimbs widths gap` at
`col, col + 1, ...` recovers `(gap : F)` whenever `gap < 2 ^ widths.sum`. -/
theorem gapExpr_denote_of_limbs :
    ∀ (widths : List Nat) (col gap : Nat) (b : Var → F),
      gap < 2 ^ widths.sum →
      (∀ i < widths.length, b (col + i) = (((gapLimbs widths gap).getD i 0 : Nat) : F)) →
      (gapExpr widths col).denote b = (gap : F)
  | [], col, gap, b, hlt, _ => by
      have hzero : gap = 0 := by simp at hlt; omega
      subst hzero
      simp [gapExpr, Scalar.Circuit.ArithExpr.denote]
  | width :: widths, col, gap, b, hlt, hlimbs => by
      have hdiv : gap / 2 ^ width < 2 ^ widths.sum := by
        rw [List.sum_cons, Nat.pow_add] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      have h0 : b col = ((gap % 2 ^ width : Nat) : F) := by
        simpa [gapLimbs] using hlimbs 0 (by simp)
      have htail : (gapExpr widths (col + 1)).denote b = ((gap / 2 ^ width : Nat) : F) := by
        apply gapExpr_denote_of_limbs widths (col + 1) (gap / 2 ^ width) b hdiv
        intro i hi
        have h := hlimbs (i + 1) (Nat.succ_lt_succ hi)
        simpa [gapLimbs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simp only [gapExpr, Scalar.Circuit.ArithExpr.denote]
      change b col + ((2 ^ width : Nat) : F) * (gapExpr widths (col + 1)).denote b = (gap : F)
      rw [h0, htail, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

end GapLimbs

/-! ## Intra-SCC derivation height and slot budgets -/

section SCCHeight

variable [Field F] [DecidableEq F] {source : System F} {rom : WireROM F}

mutual
  /-- Intra-SCC call height of a derivation tree under `cfg`. Non-recursive chips and static
  leaves have `sccHeight = 0`; recursive chips take `max` of `sccHeight child + 1` over all
  enabled intra-SCC children (defaulting to `0` when there are none). -/
  def sccHeight (cfg : Config) : {m : Message F} → Derivation source rom m → Nat
    | _, .table _ => 0
    | _, .node chip _ _ _ children =>
        if cfg.recursive chip.name then
          forestSccHeight cfg (cfg.rank chip.name) children
        else 0

  /-- Maximum `(sccHeight child + 1)` across all children in the SCC of rank `r`. -/
  def forestSccHeight (cfg : Config) (r : Nat) :
      {ms : List (Message F)} → Derivations source rom ms → Nat
    | [], .nil => 0
    | m :: _, .cons head tail =>
        let h := if cfg.recursive m.channel && cfg.rank m.channel == r then
          sccHeight cfg head + 1
        else 0
        max h (forestSccHeight cfg r tail)
end

/-- Extract the list of `sccHeight`s of the children in a premise forest. -/
def forestSccHeights (cfg : Config) :
    {ms : List (Message F)} → Derivations source rom ms → List Nat
  | _, .nil => []
  | _, .cons head tail => sccHeight cfg head :: forestSccHeights cfg tail

@[simp] theorem forestSccHeights_length (cfg : Config) :
    ∀ {ms : List (Message F)} (children : Derivations source rom ms),
      (forestSccHeights cfg children).length = ms.length
  | _, .nil => rfl
  | _, .cons _ tail => congrArg (· + 1) (forestSccHeights_length cfg tail)

mutual
  /-- Maximum `sccHeight` over `tree` and all of its descendant subtrees (including lower-rank
  SCCs reached across `.external` or `.plain` calls). -/
  def maxSccHeight (cfg : Config) : {m : Message F} → Derivation source rom m → Nat
    | _, .table _ => 0
    | _, .node chip row lookup valid children =>
        max (sccHeight cfg (.node chip row lookup valid children)) (forestMaxSccHeight cfg children)

  def forestMaxSccHeight (cfg : Config) :
      {ms : List (Message F)} → Derivations source rom ms → Nat
    | _, .nil => 0
    | _, .cons head tail => max (maxSccHeight cfg head) (forestMaxSccHeight cfg tail)
end

theorem sccHeight_le_maxSccHeight (cfg : Config) :
    ∀ {m : Message F} (tree : Derivation source rom m),
      sccHeight cfg tree ≤ maxSccHeight cfg tree
  | _, .table _ => le_refl 0
  | _, .node _ _ _ _ _ => Nat.le_max_left _ _

mutual
  theorem sccHeight_le_height (cfg : Config) :
      ∀ {m : Message F} (tree : Derivation source rom m),
        sccHeight cfg tree ≤ tree.height
    | _, .table _ => le_refl 0
    | _, .node chip _ _ _ children => by
        simp only [sccHeight, Derivation.height]
        split
        · exact forestSccHeight_le_height cfg (cfg.rank chip.name) children
        · exact Nat.zero_le _

  theorem forestSccHeight_le_height (cfg : Config) (r : Nat) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms),
        forestSccHeight cfg r children ≤ children.height + 1
    | [], .nil => Nat.zero_le _
    | m :: _, .cons head tail => by
        simp only [forestSccHeight, Derivations.height]
        refine Nat.max_le.mpr ⟨?_, ?_⟩
        · split
          · exact Nat.add_le_add_right
              ((sccHeight_le_height cfg head).trans (Nat.le_max_left _ _)) 1
          · exact Nat.zero_le _
        · exact (forestSccHeight_le_height cfg r tail).trans
            (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
end

mutual
  theorem maxSccHeight_le_height (cfg : Config) :
      ∀ {m : Message F} (tree : Derivation source rom m),
        maxSccHeight cfg tree ≤ tree.height
    | _, .table _ => le_refl 0
    | _, .node chip row lookup valid children => by
        simp only [maxSccHeight]
        exact Nat.max_le.mpr ⟨sccHeight_le_height cfg (.node chip row lookup valid children),
          (forestMaxSccHeight_le_height cfg children).trans (Nat.le_succ _)⟩

  theorem forestMaxSccHeight_le_height (cfg : Config) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms),
        forestMaxSccHeight cfg children ≤ children.height
    | _, .nil => le_refl 0
    | _, .cons head tail =>
        Nat.max_le.mpr
          ⟨(maxSccHeight_le_height cfg head).trans (Nat.le_max_left _ _),
           (forestMaxSccHeight_le_height cfg tail).trans (Nat.le_max_right _ _)⟩
end

/-- Every intra-SCC child in a premise forest has `sccHeight + 1 ≤ dCaller`. -/
def BoundIntra (cfg : Config) (r dCaller : Nat) : List (Message F) → List Nat → Prop
  | [], _ => True
  | _, [] => False
  | m :: ms, d :: ds =>
      (cfg.recursive m.channel = true → cfg.rank m.channel = r → d + 1 ≤ dCaller) ∧
        BoundIntra cfg r dCaller ms ds

omit [Field F] [DecidableEq F] in
private theorem BoundIntra.mono {cfg : Config} {r d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {ms : List (Message F)} {ds : List Nat},
      BoundIntra cfg r d₁ ms ds → BoundIntra cfg r d₂ ms ds
  | [], _, _ => trivial
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨hhead, htail⟩ =>
      ⟨fun hr hrank => (hhead hr hrank).trans hle, BoundIntra.mono hle htail⟩

private theorem forest_boundIntra (cfg : Config) (r : Nat) :
    ∀ {ms : List (Message F)} (children : Derivations source rom ms),
      BoundIntra cfg r (forestSccHeight cfg r children) ms (forestSccHeights cfg children)
  | [], .nil => trivial
  | m :: _, .cons head tail => by
      refine ⟨?_, ?_⟩
      · intro hrec hrank
        simp only [forestSccHeight, hrec, hrank, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact Nat.le_max_left _ _
      · exact (forest_boundIntra cfg r tail).mono (Nat.le_max_right _ _)

/-- Pointwise property on each enabled `(send, kind)` slot paired with its child depth `dChild`. -/
def ForallEnabled (a : Var → F) (P : Send F × SlotKind → Nat → Prop) :
    List (Send F × SlotKind) → List Nat → Prop
  | [], _ => True
  | (send, kind) :: rest, ds =>
      if send.enable.denote a = 1 then
        match ds with
        | [] => False
        | dChild :: restDs => P (send, kind) dChild ∧ ForallEnabled a P rest restDs
      else
        ForallEnabled a P rest ds

/-- Slot-level exactness predicate: every enabled `.exact` slot satisfies `dCaller = dChild + 1`. -/
abbrev ExactSlotsOK (_cfg : Config) (dCaller : Nat) (a : Var → F)
    (pairs : List (Send F × SlotKind)) (ds : List Nat) : Prop :=
  ForallEnabled a (fun p dChild => p.2 = .exact → dCaller = dChild + 1) pairs ds

/-- Slot-level gap-budget predicate: every enabled `.gap` slot satisfies
`dCaller - 1 - dChild < 2 ^ cfg.bits`. -/
abbrev GapSlotsOK (cfg : Config) (dCaller : Nat) (a : Var → F)
    (pairs : List (Send F × SlotKind)) (ds : List Nat) : Prop :=
  ForallEnabled a (fun p dChild => p.2 = .gap → dCaller - 1 - dChild < 2 ^ cfg.bits) pairs ds

mutual
  /-- Tree-level exact-slot balance: every enabled `.exact` slot in `tree` has a child whose
  `sccHeight` is `dCaller - 1`. Automatically discharged by `ExactExclusive` (and hence by
  `SingleIntraExact` or `NoExactSlots`). -/
  def ExactSlotsBalanced (cfg : Config) : {m : Message F} → Derivation source rom m → Prop
    | _, .table _ => True
    | _, .node chip row lookup valid children =>
        ExactSlotsOK cfg (sccHeight cfg (.node chip row lookup valid children)) row.assignment
          (chip.sends.zip (cfg.plan chip.name).slots) (forestSccHeights cfg children) ∧
        ForestExactSlotsBalanced cfg children

  def ForestExactSlotsBalanced (cfg : Config) :
      {ms : List (Message F)} → Derivations source rom ms → Prop
    | _, .nil => True
    | _, .cons head tail => ExactSlotsBalanced cfg head ∧ ForestExactSlotsBalanced cfg tail
end

mutual
  /-- Tree-level gap budget: every enabled `.gap` slot in `tree` has `dCaller - 1 - dChild < 2 ^ cfg.bits`.
  Automatically discharged by `maxSccHeight cfg tree ≤ 2 ^ cfg.bits`, `tree.height ≤ 2 ^ cfg.bits`,
  or `NoGapSlots cfg source`. -/
  def GapBudget (cfg : Config) : {m : Message F} → Derivation source rom m → Prop
    | _, .table _ => True
    | _, .node chip row lookup valid children =>
        GapSlotsOK cfg (sccHeight cfg (.node chip row lookup valid children)) row.assignment
          (chip.sends.zip (cfg.plan chip.name).slots) (forestSccHeights cfg children) ∧
        ForestGapBudget cfg children

  def ForestGapBudget (cfg : Config) :
      {ms : List (Message F)} → Derivations source rom ms → Prop
    | _, .nil => True
    | _, .cons head tail => GapBudget cfg head ∧ ForestGapBudget cfg tail
end

/-- No chip uses any `.gap` slot (e.g., all recursion is exempt or `.exact`). -/
def NoGapSlots (cfg : Config) (source : System F) : Prop :=
  ∀ chip ∈ source.chips, ∀ kind ∈ (cfg.plan chip.name).slots, kind ≠ .gap

/-- No chip uses any `.exact` slot (all intra-SCC slots are `.gap`). -/
def NoExactSlots (cfg : Config) (source : System F) : Prop :=
  ∀ chip ∈ source.chips, ∀ kind ∈ (cfg.plan chip.name).slots, kind ≠ .exact

/-- Every chip with an `.exact` slot has at most one intra-SCC send (case 1 of `Depth.Classify`). -/
def SingleIntraExact (cfg : Config) (source : System F) : Prop :=
  ∀ chip ∈ source.chips, .exact ∈ (cfg.plan chip.name).slots →
    (chip.sends.filter fun s => cfg.recursive s.channel && cfg.rank s.channel == cfg.rank chip.name).length ≤ 1

/-- Semantic exclusivity invariant enforced by `Depth.Classify`: whenever an `.exact` slot is
enabled on a valid row of `chip`, no other intra-SCC slot of `chip` is enabled on that row. -/
def ExactExclusive (cfg : Config) (source : System F) (rom : WireROM F) : Prop :=
  ∀ chip ∈ source.chips, ∀ row : Row F, chip.ValidRow rom row →
    ∀ (i j : Nat)
      (hi : i < (chip.sends.zip (cfg.plan chip.name).slots).length)
      (hj : j < (chip.sends.zip (cfg.plan chip.name).slots).length),
      (chip.sends.zip (cfg.plan chip.name).slots)[i].2 = .exact →
      (chip.sends.zip (cfg.plan chip.name).slots)[i].1.enable.denote row.assignment = 1 →
      (chip.sends.zip (cfg.plan chip.name).slots)[j].1.enable.denote row.assignment = 1 →
      cfg.recursive (chip.sends.zip (cfg.plan chip.name).slots)[j].1.channel = true →
      cfg.rank (chip.sends.zip (cfg.plan chip.name).slots)[j].1.channel = cfg.rank chip.name →
      i = j

private theorem length_filter_ge_two {α : Type} (p : α → Bool) :
    ∀ (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      i ≠ j → p l[i] = true → p l[j] = true → 2 ≤ (l.filter p).length
  | [], _, _, hi, _, _, _, _ => by cases hi
  | x :: xs, 0, 0, _, _, hne, _, _ => absurd rfl hne
  | x :: xs, 0, j + 1, _, hj, _, hx, hjx => by
      simp only [List.getElem_cons_zero] at hx
      simp only [List.getElem_cons_succ] at hjx
      have hpos : 0 < (xs.filter p).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hjx⟩)
      simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons]
      omega
  | x :: xs, i + 1, 0, hi, _, _, hix, hx => by
      simp only [List.getElem_cons_zero] at hx
      simp only [List.getElem_cons_succ] at hix
      have hpos : 0 < (xs.filter p).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hix⟩)
      simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons]
      omega
  | x :: xs, i + 1, j + 1, hi, hj, hne, hix, hjx => by
      have hrec := length_filter_ge_two p xs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        (fun h => hne (congrArg Nat.succ h)) hix hjx
      simp only [List.filter_cons]
      split
      · simp only [List.length_cons]; omega
      · exact hrec

omit [DecidableEq F] in
theorem exactExclusive_of_singleIntraExact (facts : LiftFacts cfg source)
    (hsingle : SingleIntraExact cfg source) : ExactExclusive cfg source rom := by
  intro chip hchip row _ i j hi hj hexact _ _ hrecj hrankj
  by_contra hne
  have hmemi : (chip.sends.zip (cfg.plan chip.name).slots)[i] ∈
      chip.sends.zip (cfg.plan chip.name).slots := List.getElem_mem hi
  have hslotMem : .exact ∈ (cfg.plan chip.name).slots :=
    hexact ▸ (List.of_mem_zip hmemi).2
  have hle := hsingle chip hchip hslotMem
  have hintra := facts.slotIntra chip hchip _ hmemi (Or.inl hexact)
  have hi' : i < chip.sends.length := by
    rw [List.length_zip] at hi; exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hj' : j < chip.sends.length := by
    rw [List.length_zip] at hj; exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hpi : (cfg.recursive chip.sends[i].channel &&
      cfg.rank chip.sends[i].channel == cfg.rank chip.name) = true := by
    have h1 : (chip.sends.zip (cfg.plan chip.name).slots)[i].1 = chip.sends[i] := by
      simp [List.getElem_zip]
    exact Bool.and_eq_true_iff.mpr
      ⟨by simpa only [h1] using hintra.2.1, beq_iff_eq.mpr (by simpa only [h1] using hintra.2.2)⟩
  have hpj : (cfg.recursive chip.sends[j].channel &&
      cfg.rank chip.sends[j].channel == cfg.rank chip.name) = true := by
    have h1 : (chip.sends.zip (cfg.plan chip.name).slots)[j].1 = chip.sends[j] := by
      simp [List.getElem_zip]
    exact Bool.and_eq_true_iff.mpr
      ⟨by simpa only [h1] using hrecj, beq_iff_eq.mpr (by simpa only [h1] using hrankj)⟩
  have hge := length_filter_ge_two
    (fun s : Send F => cfg.recursive s.channel && cfg.rank s.channel == cfg.rank chip.name)
    chip.sends hi' hj' hne hpi hpj
  omega

omit [Field F] [DecidableEq F] in
theorem singleIntraExact_of_noExactSlots (hno : NoExactSlots cfg source) :
    SingleIntraExact cfg source :=
  fun chip hchip hmem => absurd rfl (hno chip hchip .exact hmem)

omit [DecidableEq F] in
theorem exactExclusive_of_noExactSlots (facts : LiftFacts cfg source)
    (hno : NoExactSlots cfg source) : ExactExclusive cfg source rom :=
  exactExclusive_of_singleIntraExact facts (singleIntraExact_of_noExactSlots hno)

/-! ### Discharging `GapBudget` and `ExactSlotsBalanced` -/

private theorem forallEnabled_of_index (a : Var → F) (P : Send F × SlotKind → Nat → Prop) :
    ∀ (pairs : List (Send F × SlotKind)) (ds : List Nat),
      ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length →
      (∀ (i : Nat) (hi : i < pairs.length),
        pairs[i].1.enable.denote a = 1 →
        ∀ dChild, ds[(((pairs.take i).map Prod.fst).filterMap (enabled a)).length]? = some dChild →
          P pairs[i] dChild) →
      ForallEnabled a P pairs ds
  | [], _, _, _ => trivial
  | (send, kind) :: rest, ds, hlen, hstep => by
      simp only [ForallEnabled]
      by_cases hon : send.enable.denote a = 1
      · simp only [hon, ↓reduceIte]
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen
        cases ds with
        | nil => simp at hlen
        | cons dChild restDs =>
            refine ⟨hstep 0 (Nat.zero_lt_succ _) hon dChild (by simp),
              forallEnabled_of_index a P rest restDs (by simpa using hlen)
                (fun i hi hon' dAt hget =>
                  hstep (i + 1) (Nat.succ_lt_succ hi) hon' dAt (by simpa [enabled, hon] using hget))⟩
      · simp only [hon, ↓reduceIte]
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen
        exact forallEnabled_of_index a P rest ds hlen (fun i hi hon' dAt hget =>
          hstep (i + 1) (Nat.succ_lt_succ hi) hon' dAt (by simpa [enabled, hon] using hget))

private theorem gapSlotsOK_of_bound (cfg : Config) (r dCaller : Nat) (a : Var → F)
    (hbound : dCaller ≤ 2 ^ cfg.bits) :
    ∀ (pairs : List (Send F × SlotKind)) (ds : List Nat),
      ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length →
      BoundIntra cfg r dCaller ((pairs.map Prod.fst).filterMap (enabled a)) ds →
      (∀ p ∈ pairs, p.2 = .gap → cfg.recursive p.1.channel = true ∧ cfg.rank p.1.channel = r) →
      GapSlotsOK cfg dCaller a pairs ds
  | [], _, _, _, _ => trivial
  | (send, kind) :: rest, ds, hlen, hbnd, hintra => by
      simp only [GapSlotsOK, ForallEnabled]
      by_cases hon : send.enable.denote a = 1
      · simp only [hon, ↓reduceIte]
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen hbnd
        cases ds with
        | nil => simp at hlen
        | cons dChild restDs =>
            refine ⟨?_, gapSlotsOK_of_bound cfg r dCaller a hbound rest restDs
              (by simpa using hlen) hbnd.2 (fun p hp => hintra p (List.mem_cons_of_mem _ hp))⟩
            intro hgap
            have ⟨hrec, hrank⟩ := hintra (send, kind) List.mem_cons_self hgap
            have hle : dChild + 1 ≤ dCaller := hbnd.1 hrec hrank
            omega
      · simp only [hon, ↓reduceIte]
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen hbnd
        exact gapSlotsOK_of_bound cfg r dCaller a hbound rest ds hlen hbnd
          (fun p hp => hintra p (List.mem_cons_of_mem _ hp))

private theorem gapSlotsOK_of_noGap (cfg : Config) (dCaller : Nat) (a : Var → F)
    (pairs : List (Send F × SlotKind)) (ds : List Nat)
    (hlen : ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length)
    (hno : ∀ p ∈ pairs, p.2 ≠ .gap) :
    GapSlotsOK cfg dCaller a pairs ds :=
  forallEnabled_of_index a _ pairs ds hlen fun i hi _ _ _ hgap =>
    absurd hgap (hno pairs[i] (List.getElem_mem hi))

mutual
  /-- Any derivation tree whose `maxSccHeight` fits in `2 ^ cfg.bits` satisfies `GapBudget`. -/
  theorem gapBudget_of_maxSccHeight (facts : LiftFacts cfg source) :
      ∀ {m : Message F} (tree : Derivation source rom m),
        maxSccHeight cfg tree ≤ 2 ^ cfg.bits → GapBudget cfg tree
    | _, .table _, _ => by simp [GapBudget]
    | _, .node chip row lookup valid children, hmax => by
        let tree : Derivation source rom (chip.receive row) := .node chip row lookup valid children
        have hchip : chip ∈ source.chips := List.mem_of_find?_eq_some lookup
        have hzip : (chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst = chip.sends :=
          List.map_fst_zip (facts.length chip hchip).symm.le
        have hpremEq : chip.premises row =
            ((chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst).filterMap
              (enabled row.assignment) := by
          rw [hzip]; rfl
        have hlen : (forestSccHeights cfg children).length =
            (((chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst).filterMap
              (enabled row.assignment)).length := by
          rw [forestSccHeights_length, hpremEq]
        simp only [GapBudget]
        refine ⟨?_, forestGapBudget_of_maxSccHeight facts children
          ((Nat.le_max_right _ _).trans hmax)⟩
        by_cases hrec : cfg.recursive chip.name = true
        · have hd : sccHeight cfg tree = forestSccHeight cfg (cfg.rank chip.name) children := by
            simp [tree, sccHeight, hrec]
          have hbound : sccHeight cfg tree ≤ 2 ^ cfg.bits :=
            (sccHeight_le_maxSccHeight cfg tree).trans hmax
          have hbnd : BoundIntra cfg (cfg.rank chip.name) (sccHeight cfg tree)
              (((chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst).filterMap
                (enabled row.assignment)) (forestSccHeights cfg children) := by
            rw [hd, ← hpremEq]
            exact forest_boundIntra cfg (cfg.rank chip.name) children
          exact gapSlotsOK_of_bound cfg (cfg.rank chip.name) (sccHeight cfg tree) row.assignment
            hbound _ _ hlen hbnd
            (fun p hp hgap => ⟨(facts.slotIntra chip hchip p hp (Or.inr hgap)).2.1,
              (facts.slotIntra chip hchip p hp (Or.inr hgap)).2.2⟩)
        · apply gapSlotsOK_of_noGap cfg (sccHeight cfg tree) row.assignment _ _ hlen
          intro p hp hgap
          exact hrec (facts.slotIntra chip hchip p hp (Or.inr hgap)).1

  theorem forestGapBudget_of_maxSccHeight (facts : LiftFacts cfg source) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms),
        forestMaxSccHeight cfg children ≤ 2 ^ cfg.bits → ForestGapBudget cfg children
    | _, .nil, _ => by simp [ForestGapBudget]
    | _, .cons head tail, hmax => by
        simp only [ForestGapBudget]
        exact ⟨gapBudget_of_maxSccHeight facts head ((Nat.le_max_left _ _).trans hmax),
          forestGapBudget_of_maxSccHeight facts tail ((Nat.le_max_right _ _).trans hmax)⟩
end

/-- Any derivation tree whose overall height fits in `2 ^ cfg.bits` satisfies `GapBudget`. -/
theorem gapBudget_of_height (facts : LiftFacts cfg source) {m : Message F}
    (tree : Derivation source rom m) (hheight : tree.height ≤ 2 ^ cfg.bits) :
    GapBudget cfg tree :=
  gapBudget_of_maxSccHeight facts tree ((maxSccHeight_le_height cfg tree).trans hheight)

mutual
  /-- When no chip uses `.gap` slots, `GapBudget` holds unconditionally for every derivation tree. -/
  theorem gapBudget_of_noGapSlots (facts : LiftFacts cfg source) (hno : NoGapSlots cfg source) :
      ∀ {m : Message F} (tree : Derivation source rom m), GapBudget cfg tree
    | _, .table _ => by simp [GapBudget]
    | _, .node chip row lookup valid children => by
        let tree : Derivation source rom (chip.receive row) := .node chip row lookup valid children
        have hchip : chip ∈ source.chips := List.mem_of_find?_eq_some lookup
        have hzip : (chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst = chip.sends :=
          List.map_fst_zip (facts.length chip hchip).symm.le
        have hpremEq : chip.premises row =
            ((chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst).filterMap
              (enabled row.assignment) := by
          rw [hzip]; rfl
        have hlen : (forestSccHeights cfg children).length =
            (((chip.sends.zip (cfg.plan chip.name).slots).map Prod.fst).filterMap
              (enabled row.assignment)).length := by
          rw [forestSccHeights_length, hpremEq]
        simp only [GapBudget]
        exact ⟨gapSlotsOK_of_noGap cfg (sccHeight cfg tree) row.assignment _ _ hlen
          (fun p hp => hno chip hchip p.2 (List.of_mem_zip hp).2),
          forestGapBudget_of_noGapSlots facts hno children⟩

  theorem forestGapBudget_of_noGapSlots (facts : LiftFacts cfg source)
      (hno : NoGapSlots cfg source) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms), ForestGapBudget cfg children
    | _, .nil => by simp [ForestGapBudget]
    | _, .cons head tail => by
        simp only [ForestGapBudget]
        exact ⟨gapBudget_of_noGapSlots facts hno head, forestGapBudget_of_noGapSlots facts hno tail⟩
end

private theorem forestSccHeight_le_of_boundIntra (cfg : Config) (r cap : Nat) :
    ∀ {ms : List (Message F)} (children : Derivations source rom ms),
      BoundIntra cfg r cap ms (forestSccHeights cfg children) →
      forestSccHeight cfg r children ≤ cap
  | [], .nil, _ => Nat.zero_le _
  | m :: _, .cons head tail, h => by
      simp only [forestSccHeights, BoundIntra] at h
      obtain ⟨hhead, htail⟩ := h
      simp only [forestSccHeight]
      refine Nat.max_le.mpr ⟨?_, forestSccHeight_le_of_boundIntra cfg r cap tail htail⟩
      by_cases hcond : (cfg.recursive m.channel && cfg.rank m.channel == r) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hhead hcond.1 hcond.2
      · simp [hcond]

private theorem boundIntra_of_no_intra (cfg : Config) (r cap : Nat) (a : Var → F) :
    ∀ (ps : List (Send F × SlotKind)) (ds : List Nat),
      ds.length = ((ps.map Prod.fst).filterMap (enabled a)).length →
      (∀ p ∈ ps, p.1.enable.denote a = 1 →
        cfg.recursive p.1.channel = true → cfg.rank p.1.channel = r → False) →
      BoundIntra cfg r cap ((ps.map Prod.fst).filterMap (enabled a)) ds
  | [], _, _, _ => trivial
  | hd :: tl, ds, hlen, hno => by
      by_cases hon : hd.1.enable.denote a = 1
      · have hfm : ((hd :: tl).map Prod.fst).filterMap (enabled a) =
            hd.1.message a :: (tl.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen ⊢
        cases ds with
        | nil => simp at hlen
        | cons _ tlDs =>
            exact ⟨fun hr hrank => False.elim (hno hd List.mem_cons_self hon hr hrank),
              boundIntra_of_no_intra cfg r cap a tl tlDs (by simpa using hlen)
                (fun p hp => hno p (List.mem_cons_of_mem _ hp))⟩
      · have hfm : ((hd :: tl).map Prod.fst).filterMap (enabled a) =
            (tl.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen ⊢
        exact boundIntra_of_no_intra cfg r cap a tl ds hlen
          (fun p hp => hno p (List.mem_cons_of_mem _ hp))

private theorem boundIntra_of_exclusive (cfg : Config) (r : Nat) (a : Var → F) :
    ∀ (pairs : List (Send F × SlotKind)) (ds : List Nat) (i : Nat) (hi : i < pairs.length)
      (dTarget : Nat),
      ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length →
      (∀ (j : Nat) (hj : j < pairs.length),
        pairs[j].1.enable.denote a = 1 →
        cfg.recursive pairs[j].1.channel = true →
        cfg.rank pairs[j].1.channel = r →
        j = i) →
      (∀ (dAt : Nat),
        ((pairs.take i).map Prod.fst).filterMap (enabled a) |>.length |> fun k =>
          ds[k]? = some dAt → dAt = dTarget) →
      BoundIntra cfg r (dTarget + 1) ((pairs.map Prod.fst).filterMap (enabled a)) ds
  | [], _, _, hi, _, _, _, _ => by cases hi
  | (send, kind) :: rest, ds, i, hi, dTarget, hlen, hexcl, hat => by
      by_cases hon : send.enable.denote a = 1
      · have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen ⊢
        cases ds with
        | nil => simp at hlen
        | cons dChild restDs =>
            cases i with
            | zero =>
                refine ⟨fun _ _ => by have hEq := hat dChild (by simp); omega,
                  boundIntra_of_no_intra cfg r (dTarget + 1) a rest restDs (by simpa using hlen)
                    (fun p hp hon' hr' hrank' => by
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
                      cases hexcl (j + 1) (Nat.succ_lt_succ hj) hon' hr' hrank')⟩
            | succ i' =>
                refine ⟨fun hrec hrank => (by cases hexcl 0 (Nat.zero_lt_succ _) hon hrec hrank),
                  boundIntra_of_exclusive cfg r a rest restDs i' (Nat.lt_of_succ_lt_succ hi)
                    dTarget (by simpa using hlen)
                    (fun j hj hon' hr' hrank' =>
                      Nat.succ.inj (hexcl (j + 1) (Nat.succ_lt_succ hj) hon' hr' hrank'))
                    (fun dAt hget => hat dAt (by simpa [enabled, hon] using hget))⟩
      · have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen ⊢
        cases i with
        | zero =>
            exact boundIntra_of_no_intra cfg r (dTarget + 1) a rest ds hlen
              (fun p hp hon' hr' hrank' => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
                cases hexcl (j + 1) (Nat.succ_lt_succ hj) hon' hr' hrank')
        | succ i' =>
            exact boundIntra_of_exclusive cfg r a rest ds i' (Nat.lt_of_succ_lt_succ hi)
              dTarget hlen
              (fun j hj hon' hr' hrank' =>
                Nat.succ.inj (hexcl (j + 1) (Nat.succ_lt_succ hj) hon' hr' hrank'))
              (fun dAt hget => hat dAt (by simpa [enabled, hon] using hget))

omit [Field F] [DecidableEq F] in
private theorem boundIntra_getElem (cfg : Config) (r dCaller : Nat) :
    ∀ {ms : List (Message F)} {ds : List Nat},
      BoundIntra cfg r dCaller ms ds →
      ∀ (k : Nat) (hk : k < ms.length) (d : Nat),
        ds[k]? = some d →
        cfg.recursive ms[k].channel = true → cfg.rank ms[k].channel = r →
        d + 1 ≤ dCaller
  | [], _, _, _, hk, _, _, _, _ => by cases hk
  | _ :: _, [], hbnd, _, _, _, _, _, _ => False.elim hbnd
  | _ :: _, _ :: _, ⟨hhead, _⟩, 0, _, d, hget, hr, hrank => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact hhead hr hrank
  | _ :: ms, _ :: ds, ⟨_, htail⟩, k + 1, hk, d, hget, hr, hrank =>
      boundIntra_getElem cfg r dCaller htail k (Nat.lt_of_succ_lt_succ hk) d
        (by simpa using hget) hr hrank

private theorem filterMap_take_getElem (a : Var → F) :
    ∀ (pairs : List (Send F × SlotKind)) (i : Nat) (hi : i < pairs.length),
      pairs[i].1.enable.denote a = 1 →
      ∃ hk : (((pairs.take i).map Prod.fst).filterMap (enabled a)).length <
          ((pairs.map Prod.fst).filterMap (enabled a)).length,
        (((pairs.map Prod.fst).filterMap (enabled a))[
          (((pairs.take i).map Prod.fst).filterMap (enabled a)).length]'hk) =
          pairs[i].1.message a
  | [], _, hi, _ => by cases hi
  | (send, kind) :: rest, 0, _, hon => by
      simp only [List.getElem_cons_zero] at hon
      refine ⟨by simp [enabled, hon], ?_⟩
      simp [enabled, hon]
  | (send, kind) :: rest, i + 1, hi, hon => by
      obtain ⟨hk, hEq⟩ := filterMap_take_getElem a rest i (Nat.lt_of_succ_lt_succ hi) hon
      by_cases hon0 : send.enable.denote a = 1
      · refine ⟨by simpa [enabled, hon0] using Nat.succ_lt_succ hk, ?_⟩
        simpa [enabled, hon0] using hEq
      · refine ⟨by simpa [enabled, hon0] using hk, ?_⟩
        simpa [enabled, hon0] using hEq

mutual
  /-- Any derivation tree in a system satisfying `ExactExclusive` automatically satisfies
  `ExactSlotsBalanced`. -/
  theorem exactSlotsBalanced_of_exactExclusive (facts : LiftFacts cfg source)
      (hexcl : ExactExclusive cfg source rom) :
      ∀ {m : Message F} (tree : Derivation source rom m), ExactSlotsBalanced cfg tree
    | _, .table _ => by simp [ExactSlotsBalanced]
    | _, .node chip row lookup valid children => by
        let tree : Derivation source rom (chip.receive row) := .node chip row lookup valid children
        have hchip : chip ∈ source.chips := List.mem_of_find?_eq_some lookup
        set pairs := chip.sends.zip (cfg.plan chip.name).slots
        have hzip : pairs.map Prod.fst = chip.sends :=
          List.map_fst_zip (facts.length chip hchip).symm.le
        have hpremEq : chip.premises row = (pairs.map Prod.fst).filterMap (enabled row.assignment) := by
          rw [hzip]; rfl
        have hlen : (forestSccHeights cfg children).length =
            ((pairs.map Prod.fst).filterMap (enabled row.assignment)).length := by
          rw [forestSccHeights_length, hpremEq]
        simp only [ExactSlotsBalanced]
        refine ⟨forallEnabled_of_index row.assignment _ pairs
          (forestSccHeights cfg children) hlen ?_,
          forestExactSlotsBalanced_of_exactExclusive facts hexcl children⟩
        intro i hi hon dChild hget hexact
        have hpairMem : pairs[i] ∈ pairs := List.getElem_mem hi
        have ⟨hrecChip, hrecCallee, hrankEq⟩ := facts.slotIntra chip hchip _ hpairMem (Or.inl hexact)
        have hd : sccHeight cfg tree = forestSccHeight cfg (cfg.rank chip.name) children := by
          simp [tree, sccHeight, hrecChip]
        rw [hd]
        have hbnd : BoundIntra cfg (cfg.rank chip.name)
            (forestSccHeight cfg (cfg.rank chip.name) children)
            ((pairs.map Prod.fst).filterMap (enabled row.assignment))
            (forestSccHeights cfg children) := by
          rw [← hpremEq]
          exact forest_boundIntra cfg (cfg.rank chip.name) children
        obtain ⟨hk, hmsgEq⟩ := filterMap_take_getElem row.assignment pairs i hi hon
        have hge : dChild + 1 ≤ forestSccHeight cfg (cfg.rank chip.name) children := by
          apply boundIntra_getElem cfg (cfg.rank chip.name) _ hbnd _ hk dChild hget
          · rw [hmsgEq]; exact hrecCallee
          · rw [hmsgEq]; exact hrankEq
        have hupper : BoundIntra cfg (cfg.rank chip.name) (dChild + 1)
            ((pairs.map Prod.fst).filterMap (enabled row.assignment))
            (forestSccHeights cfg children) := by
          apply boundIntra_of_exclusive cfg (cfg.rank chip.name) row.assignment pairs
            (forestSccHeights cfg children) i hi dChild hlen
          · intro j hj honj hrecj hrankj
            exact (hexcl chip hchip row valid i j hi hj hexact hon honj hrecj hrankj).symm
          · intro dAt hget'
            rw [hget] at hget'
            exact (Option.some.inj hget').symm
        have hle : forestSccHeight cfg (cfg.rank chip.name) children ≤ dChild + 1 := by
          apply forestSccHeight_le_of_boundIntra cfg (cfg.rank chip.name) (dChild + 1) children
          rwa [← hpremEq] at hupper
        omega

  theorem forestExactSlotsBalanced_of_exactExclusive (facts : LiftFacts cfg source)
      (hexcl : ExactExclusive cfg source rom) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms),
        ForestExactSlotsBalanced cfg children
    | _, .nil => by simp [ForestExactSlotsBalanced]
    | _, .cons head tail => by
        simp only [ForestExactSlotsBalanced]
        exact ⟨exactSlotsBalanced_of_exactExclusive facts hexcl head,
          forestExactSlotsBalanced_of_exactExclusive facts hexcl tail⟩
end

end SCCHeight

/-! ## Witness assignment construction for lifted rows -/

section SlotWitness

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem arithExpr_denote_congr {bound : Nat} {a b : Var → F}
    (hagree : ∀ v < bound, a v = b v) :
    ∀ {e : ArithExpr F}, e.inBounds bound = true → e.denote a = e.denote b
  | .const _, _ => rfl
  | .var v, hb => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, decide_eq_true_eq] at hb
      exact hagree v hb
  | .add l r, hb | .sub l r, hb | .mul l r, hb => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at hb
      have hl := arithExpr_denote_congr hagree hb.1
      have hr := arithExpr_denote_congr hagree hb.2
      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] at hl hr ⊢
      rw [hl, hr]

omit [DecidableEq F] in
private theorem send_agree_of_inBounds {bound : Nat} {a b : Var → F}
    (hagree : ∀ v < bound, a v = b v) {send : Send F} (hb : send.inBounds bound = true) :
    send.enable.denote a = send.enable.denote b ∧ send.message a = send.message b := by
  simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  refine ⟨arithExpr_denote_congr hagree hb.1.2, ?_⟩
  unfold Send.message
  congr 1
  · apply List.map_congr_left
    intro w hw
    apply WireValue.map_congr
    intro e he
    exact arithExpr_denote_congr hagree (hb.2 e (List.mem_flatMap.mpr ⟨w, hw, he⟩))
  · apply WireValue.map_congr
    intro v hv
    exact hagree v (hb.1.1 v hv)

/-- Populate the fresh witness columns `[col, nextColumn cfg.limbs col pairs)` for a chip's slots:
* `.external`: single column storing `(dChild : F)`
* `.gap`: `cfg.limbs.length` columns storing `gapLimbs cfg.limbs (dCaller - 1 - dChild)`
* disabled / `.plain` / `.exact`: `0`. -/
def fillSlots (cfg : Config) (dCaller : Nat) (a : Var → F) :
    Nat → List (Send F × SlotKind) → List Nat → Var → F
  | _, [], _, _ => 0
  | col, (send, kind) :: rest, ds, v =>
      let w := kind.width cfg.limbs
      if send.enable.denote a = 1 then
        match ds with
        | [] => 0
        | dChild :: restDs =>
            if col ≤ v ∧ v < col + w then
              match kind with
              | .external => (dChild : F)
              | .gap =>
                  (((gapLimbs cfg.limbs (dCaller - 1 - dChild)).getD (v - col) 0 : Nat) : F)
              | _ => 0
            else
              fillSlots cfg dCaller a (col + w) rest restDs v
      else
        fillSlots cfg dCaller a (col + w) rest ds v

/-- Full lifted witness assignment for one row of `compileChip cfg.limbs (cfg.plan chip.name) chip`. -/
def liftAssignment (cfg : Config) (chip : Chip F) (dCaller : Nat) (a : Var → F)
    (ds : List Nat) (v : Var) : F :=
  if v < chip.numVars then a v
  else if (cfg.plan chip.name).recursive && v == chip.numVars then (dCaller : F)
  else fillSlots cfg dCaller a ((cfg.plan chip.name).base chip)
    (chip.sends.zip (cfg.plan chip.name).slots) ds v

theorem liftAssignment_lt (cfg : Config) (chip : Chip F) (dCaller : Nat) (a : Var → F)
    (ds : List Nat) {v : Var} (hv : v < chip.numVars) :
    liftAssignment cfg chip dCaller a ds v = a v := by
  simp [liftAssignment, hv]

theorem liftAssignment_depth (cfg : Config) (chip : Chip F) (dCaller : Nat) (a : Var → F)
    (ds : List Nat) (hrec : (cfg.plan chip.name).recursive = true) :
    liftAssignment cfg chip dCaller a ds chip.numVars = (dCaller : F) := by
  simp [liftAssignment, hrec]

theorem liftAssignment_ge_base (cfg : Config) (chip : Chip F) (dCaller : Nat) (a : Var → F)
    (ds : List Nat) {v : Nat} (hv : (cfg.plan chip.name).base chip ≤ v) :
    liftAssignment cfg chip dCaller a ds v =
      fillSlots cfg dCaller a ((cfg.plan chip.name).base chip)
        (chip.sends.zip (cfg.plan chip.name).slots) ds v := by
  unfold liftAssignment
  have hnotlt : ¬ v < chip.numVars := by
    unfold ChipPlan.base at hv
    split at hv <;> exact Nat.not_lt.mpr (by omega)
  have hnotdepth : ((cfg.plan chip.name).recursive && v == chip.numVars) = false := by
    unfold ChipPlan.base at hv
    cases hrec : (cfg.plan chip.name).recursive with
    | false => simp
    | true =>
        simp only [hrec, ↓reduceIte] at hv
        have hne : v ≠ chip.numVars := Nat.ne_of_gt (Nat.lt_of_succ_le hv)
        simp [hne]
  simp [hnotlt, hnotdepth]

private theorem fillSlots_ge_next (cfg : Config) (dCaller : Nat) (a : Var → F)
    (col : Nat) (send : Send F) (kind : SlotKind) (rest : List (Send F × SlotKind))
    (ds : List Nat) {v : Nat} (hv : col + kind.width cfg.limbs ≤ v) :
    fillSlots cfg dCaller a col ((send, kind) :: rest) ds v =
      if send.enable.denote a = 1 then
        match ds with
        | [] => 0
        | _ :: restDs => fillSlots cfg dCaller a (col + kind.width cfg.limbs) rest restDs v
      else
        fillSlots cfg dCaller a (col + kind.width cfg.limbs) rest ds v := by
  simp only [fillSlots]
  split
  · cases ds with
    | nil => rfl
    | cons dChild restDs =>
        have hnot : ¬ (col ≤ v ∧ v < col + kind.width cfg.limbs) := fun h =>
          Nat.not_lt.mpr hv h.2
        simp [hnot]
  · rfl

/-- Clean non-dependent lemma: enabled `mainSends` evaluate to `liftMessages` of the original
enabled sends. -/
theorem mainSends_filterMap_eq (cfg : Config) (isRec : Bool) (numVars r dCaller : Nat)
    (a b : Var → F)
    (hagree : ∀ v < numVars, a v = b v)
    (hdepth : isRec = true → b numVars = (dCaller : F)) :
    ∀ (col : Nat) (pairs : List (Send F × SlotKind)) (ds : List Nat),
      ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length →
      (∀ v, col ≤ v → b v = fillSlots cfg dCaller a col pairs ds v) →
      (∀ p ∈ pairs, p.1.inBounds numVars = true) →
      (∀ p ∈ pairs, p.2 = .plain ↔ cfg.recursive p.1.channel = false) →
      (∀ p ∈ pairs, p.2 = .exact ∨ p.2 = .gap →
        isRec = true ∧ cfg.recursive p.1.channel = true ∧ cfg.rank p.1.channel = r) →
      (isRec = true → BoundIntra cfg r dCaller ((pairs.map Prod.fst).filterMap (enabled a)) ds) →
      ExactSlotsOK cfg dCaller a pairs ds →
      GapSlotsOK cfg dCaller a pairs ds →
      (mainSends cfg.limbs (.var numVars) col pairs).filterMap (enabled b) =
        liftMessages cfg ((pairs.map Prod.fst).filterMap (enabled a)) ds
  | _, [], _, _, _, _, _, _, _, _, _ => by simp [mainSends, liftMessages]
  | col, (send, kind) :: rest, ds, hlen, hfill, hinb, hplain, hintra, hbnd, hexact, hgap => by
      have hsendAgree := send_agree_of_inBounds hagree (hinb (send, kind) List.mem_cons_self)
      simp only [mainSends, List.filterMap_cons]
      by_cases hon : send.enable.denote a = 1
      · have honb : send.enable.denote b = 1 := hsendAgree.1.symm.trans hon
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen hbnd ⊢
        cases ds with
        | nil => simp at hlen
        | cons dChild restDs =>
            simp only [ExactSlotsOK, ForallEnabled, hon, ↓reduceIte] at hexact
            simp only [GapSlotsOK, ForallEnabled, hon, ↓reduceIte] at hgap
            have hheadEn :
                enabled b (Send.extend send (extra cfg.limbs (.var numVars) kind col)) =
                  some ((Send.extend send (extra cfg.limbs (.var numVars) kind col)).message b) := by
              simp [enabled, honb]
            rw [hheadEn]
            simp only [liftMessages, List.cons.injEq]
            refine ⟨?_, ?_⟩
            · -- Prove the single-slot lifted message equality across all 4 `SlotKind`s.
              cases kind with
              | plain =>
                  have hpl : cfg.recursive (send.message a).channel = false :=
                    (hplain (send, .plain) List.mem_cons_self).mp rfl
                  simp only [extra, Send.extend, liftMessage_plain cfg dChild hpl]
                  exact hsendAgree.2.symm
              | external =>
                  have hrec : cfg.recursive (send.message a).channel = true := by
                    cases h : cfg.recursive send.channel
                    · exact absurd ((hplain (send, .external) List.mem_cons_self).mpr h) (by simp)
                    · exact h
                  have hcol : b col = (dChild : F) := by
                    rw [hfill col le_rfl]
                    simp [fillSlots, hon, SlotKind.width]
                  simp only [extra]
                  rw [extend_message, liftMessage_recursive cfg dChild hrec, hsendAgree.2.symm]
                  simp [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hcol, Send.message]
              | exact =>
                  have ⟨hisRec, hrec, _⟩ := hintra (send, .exact) List.mem_cons_self (Or.inl rfl)
                  have hd : dCaller = dChild + 1 := hexact.1 rfl
                  have hbn : b numVars = (dCaller : F) := hdepth hisRec
                  have hval : (dCaller : F) - 1 = (dChild : F) := by
                    rw [hd]; push_cast; ring
                  simp only [extra]
                  rw [extend_message,
                    liftMessage_recursive cfg dChild (show cfg.recursive (send.message a).channel = true from hrec),
                    hsendAgree.2.symm]
                  simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hbn, hval]
                  rfl
              | gap =>
                  have ⟨hisRec, hrec, hrank⟩ := hintra (send, .gap) List.mem_cons_self (Or.inr rfl)
                  have hbn : b numVars = (dCaller : F) := hdepth hisRec
                  have hle : dChild + 1 ≤ dCaller := (hbnd hisRec).1 hrec hrank
                  have hlt : dCaller - 1 - dChild < 2 ^ cfg.limbs.sum := hgap.1 rfl
                  have hgapVal : (gapExpr cfg.limbs col).denote b =
                      ((dCaller - 1 - dChild : Nat) : F) := by
                    apply gapExpr_denote_of_limbs cfg.limbs col (dCaller - 1 - dChild) b hlt
                    intro i hi
                    rw [hfill (col + i) (Nat.le_add_right _ _)]
                    have hrange : col ≤ col + i ∧ col + i < col + SlotKind.width cfg.limbs .gap := by
                      simp only [SlotKind.width]; omega
                    simp only [fillSlots, hon, ↓reduceIte, hrange, and_self,
                      Nat.add_sub_cancel_left]
                  have hval : (dCaller : F) - 1 - (gapExpr cfg.limbs col).denote b = (dChild : F) := by
                    rw [hgapVal]
                    have hsum : dCaller = dChild + 1 + (dCaller - 1 - dChild) := by omega
                    have hcast : (dCaller : F) = (dChild : F) + 1 + ((dCaller - 1 - dChild : Nat) : F) := by
                      conv_lhs => rw [hsum]
                      push_cast
                      ring
                    rw [hcast]
                    ring
                  simp only [extra]
                  rw [extend_message,
                    liftMessage_recursive cfg dChild (show cfg.recursive (send.message a).channel = true from hrec),
                    hsendAgree.2.symm]
                  simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hbn]
                  change Message.mk send.channel
                    ((send.message a).args ++
                      [⟨.field, [(dCaller : F) - 1 - (gapExpr cfg.limbs col).denote b]⟩])
                    (send.message a).result = _
                  rw [hval]
                  rfl
            · apply mainSends_filterMap_eq cfg isRec numVars r dCaller a b hagree hdepth
                (col + kind.width cfg.limbs) rest restDs (by simpa using hlen)
              · intro v hv
                rw [hfill v (le_trans (Nat.le_add_right _ _) hv),
                  fillSlots_ge_next cfg dCaller a col send kind rest (dChild :: restDs) hv]
                simp [hon]
              · exact fun p hp => hinb p (List.mem_cons_of_mem _ hp)
              · exact fun p hp => hplain p (List.mem_cons_of_mem _ hp)
              · exact fun p hp => hintra p (List.mem_cons_of_mem _ hp)
              · exact fun hisRec => (hbnd hisRec).2
              · exact hexact.2
              · exact hgap.2
      · have honb : send.enable.denote b ≠ 1 := fun h => hon (hsendAgree.1.trans h)
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen hbnd ⊢
        simp only [ExactSlotsOK, ForallEnabled, hon, ↓reduceIte] at hexact
        simp only [GapSlotsOK, ForallEnabled, hon, ↓reduceIte] at hgap
        have hheadOff :
            enabled b (Send.extend send (extra cfg.limbs (.var numVars) kind col)) = none := by
          simp [enabled, honb]
        rw [hheadOff]
        apply mainSends_filterMap_eq cfg isRec numVars r dCaller a b hagree hdepth
          (col + kind.width cfg.limbs) rest ds hlen
        · intro v hv
          rw [hfill v (le_trans (Nat.le_add_right _ _) hv),
            fillSlots_ge_next cfg dCaller a col send kind rest ds hv]
          simp [hon]
        · exact fun p hp => hinb p (List.mem_cons_of_mem _ hp)
        · exact fun p hp => hplain p (List.mem_cons_of_mem _ hp)
        · exact fun p hp => hintra p (List.mem_cons_of_mem _ hp)
        · exact hbnd
        · exact hexact
        · exact hgap

private theorem limbChecks_mapClaims {cfg : Config} {source : System F}
    (facts : LiftFacts cfg source) (b : Var → F) (enable : ArithExpr F) :
    ∀ (widths : List Nat) (col gap : Nat),
      (∀ w ∈ widths, w ∈ cfg.limbs) →
      (∀ i < widths.length, b (col + i) = (((gapLimbs widths gap).getD i 0 : Nat) : F)) →
      ∀ check ∈ (limbChecks widths col enable).filterMap (enabled b),
        (system cfg source).MapClaim check
  | [], _, _, _, _, check, hcheck => by simp [limbChecks] at hcheck
  | w :: ws, col, gap, hmem, hlimbs, check, hcheck => by
      simp only [limbChecks, List.filterMap_cons] at hcheck
      by_cases hon : enable.denote b = 1
      · simp only [enabled, rangeSend_enable, hon, ↓reduceIte, rangeSend_message,
          List.mem_cons] at hcheck
        rcases hcheck with rfl | hcheck
        · have h0 : b col = ((gap % 2 ^ w : Nat) : F) := by
            simpa [gapLimbs] using hlimbs 0 (by simp)
          rw [h0]
          exact facts.rangeMapClaim (hmem w List.mem_cons_self)
            (Nat.mod_lt gap (Nat.two_pow_pos w))
        · apply limbChecks_mapClaims facts b enable ws (col + 1) (gap / 2 ^ w)
            (fun w' hw' => hmem w' (List.mem_cons_of_mem _ hw'))
            (fun i hi => by
              have h := hlimbs (i + 1) (Nat.succ_lt_succ hi)
              simpa [gapLimbs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
            check hcheck
      · simp only [enabled, rangeSend_enable, hon, ↓reduceIte] at hcheck
        exact limbChecks_mapClaims facts b enable ws (col + 1) (gap / 2 ^ w)
          (fun w' hw' => hmem w' (List.mem_cons_of_mem _ hw'))
          (fun i hi => by
            have h := hlimbs (i + 1) (Nat.succ_lt_succ hi)
            simpa [gapLimbs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
          check hcheck

/-- Every enabled limb range check generated by `rangeSends` under `fillSlots` is a static
`MapClaim` of `Depth.system cfg source`. -/
theorem rangeSends_mapClaims {cfg : Config} {source : System F}
    (facts : LiftFacts cfg source) (numVars dCaller : Nat) (a b : Var → F)
    (hagree : ∀ v < numVars, a v = b v) :
    ∀ (col : Nat) (pairs : List (Send F × SlotKind)) (ds : List Nat),
      ds.length = ((pairs.map Prod.fst).filterMap (enabled a)).length →
      (∀ v, col ≤ v → b v = fillSlots cfg dCaller a col pairs ds v) →
      (∀ p ∈ pairs, p.1.inBounds numVars = true) →
      ∀ check ∈ (rangeSends cfg.limbs col pairs).filterMap (enabled b),
        (system cfg source).MapClaim check
  | _, [], _, _, _, _, check, hcheck => by simp [rangeSends] at hcheck
  | col, (send, kind) :: rest, ds, hlen, hfill, hinb, check, hcheck => by
      have hsendAgree := send_agree_of_inBounds hagree (hinb (send, kind) List.mem_cons_self)
      simp only [rangeSends, List.filterMap_append, List.mem_append] at hcheck
      by_cases hon : send.enable.denote a = 1
      · have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            send.message a :: (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen
        cases ds with
        | nil => simp at hlen
        | cons dChild restDs =>
            rcases hcheck with hhead | htail
            · split at hhead
              · rename_i hgap
                subst hgap
                apply limbChecks_mapClaims facts b send.enable cfg.limbs col
                  (dCaller - 1 - dChild) (fun _ hw => hw) _ check hhead
                intro i hi
                rw [hfill (col + i) (Nat.le_add_right _ _)]
                have hrange : col ≤ col + i ∧ col + i < col + SlotKind.width cfg.limbs .gap := by
                  simp only [SlotKind.width]; omega
                simp only [fillSlots, hon, ↓reduceIte, hrange, and_self, Nat.add_sub_cancel_left]
              · simp at hhead
            · apply rangeSends_mapClaims facts numVars dCaller a b hagree
                (col + kind.width cfg.limbs) rest restDs (by simpa using hlen)
                (fun v hv => by
                  rw [hfill v (le_trans (Nat.le_add_right _ _) hv),
                    fillSlots_ge_next cfg dCaller a col send kind rest (dChild :: restDs) hv]
                  simp [hon])
                (fun p hp => hinb p (List.mem_cons_of_mem _ hp))
                check htail
      · have honb : send.enable.denote b ≠ 1 := fun h => hon (hsendAgree.1.trans h)
        have hfm : (((send, kind) :: rest).map Prod.fst).filterMap (enabled a) =
            (rest.map Prod.fst).filterMap (enabled a) := by
          simp [enabled, hon]
        rw [hfm] at hlen
        rcases hcheck with hhead | htail
        · split at hhead
          · exfalso
            have hallOff : ∀ (ws : List Nat) (c : Nat),
                (limbChecks ws c send.enable).filterMap (enabled b) = [] := by
              intro ws
              induction ws with
              | nil => intro _; rfl
              | cons _ ws' ih =>
                  intro c
                  simp [limbChecks, enabled, rangeSend_enable, honb, ih]
            rw [hallOff] at hhead
            cases hhead
          · simp at hhead
        · apply rangeSends_mapClaims facts numVars dCaller a b hagree
            (col + kind.width cfg.limbs) rest ds hlen
            (fun v hv => by
              rw [hfill v (le_trans (Nat.le_add_right _ _) hv),
                fillSlots_ge_next cfg dCaller a col send kind rest ds hv]
              simp [hon])
            (fun p hp => hinb p (List.mem_cons_of_mem _ hp))
            check htail

end SlotWitness

/-! ## Constructive height- and row-count-preserving derivation lifting -/

section TreeLifting

variable [Field F] [DecidableEq F] {cfg : Config} {source : System F} {rom : WireROM F}

private def derivationsAppend {sys : System F} :
    {ms₁ ms₂ : List (Message F)} →
    Derivations sys rom ms₁ → Derivations sys rom ms₂ →
    Derivations sys rom (ms₁ ++ ms₂)
  | [], _, .nil, d₂ => d₂
  | _ :: _, _, .cons head tail, d₂ => .cons head (derivationsAppend tail d₂)

private theorem derivationsAppend_height {sys : System F} :
    ∀ {ms₁ ms₂ : List (Message F)} (d₁ : Derivations sys rom ms₁) (d₂ : Derivations sys rom ms₂),
      (derivationsAppend d₁ d₂).height = max d₁.height d₂.height
  | [], _, .nil, d₂ => (Nat.zero_max d₂.height).symm
  | _ :: _, _, .cons head tail, d₂ => by
      simp only [derivationsAppend, Derivations.height, derivationsAppend_height tail d₂,
        Nat.max_assoc]

private theorem derivationsAppend_rows {sys : System F} :
    ∀ {ms₁ ms₂ : List (Message F)} (d₁ : Derivations sys rom ms₁) (d₂ : Derivations sys rom ms₂),
      (derivationsAppend d₁ d₂).rows = d₁.rows ++ d₂.rows
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons head tail, d₂ => by
      simp only [derivationsAppend, Derivations.rows, derivationsAppend_rows tail d₂,
        List.append_assoc]

private def derivationsOfMapClaims {sys : System F} :
    (ms : List (Message F)) → (∀ m ∈ ms, sys.MapClaim m) → Derivations sys rom ms
  | [], _ => .nil
  | m :: ms, h =>
      .cons (.table (h m List.mem_cons_self))
        (derivationsOfMapClaims ms (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem derivationsOfMapClaims_height {sys : System F} :
    ∀ (ms : List (Message F)) (h : ∀ m ∈ ms, sys.MapClaim m),
      (derivationsOfMapClaims (rom := rom) ms h).height = 0
  | [], _ => rfl
  | _ :: ms, h => by
      simp [derivationsOfMapClaims, Derivations.height, Derivation.height,
        derivationsOfMapClaims_height ms]

private theorem derivationsOfMapClaims_rows {sys : System F} :
    ∀ (ms : List (Message F)) (h : ∀ m ∈ ms, sys.MapClaim m),
      (derivationsOfMapClaims (rom := rom) ms h).rows = []
  | [], _ => rfl
  | _ :: ms, h => by
      simp [derivationsOfMapClaims, Derivations.rows, Derivation.rows,
        derivationsOfMapClaims_rows ms]

private theorem castDerivation_height {sys : System F} {m₁ m₂ : Message F} (h : m₁ = m₂)
    (d : Derivation sys rom m₁) : (h ▸ d).height = d.height := by
  subst h; rfl

private theorem castDerivation_rows {sys : System F} {m₁ m₂ : Message F} (h : m₁ = m₂)
    (d : Derivation sys rom m₁) : (h ▸ d).rows = d.rows := by
  subst h; rfl

private theorem castDerivations_height {sys : System F} {ms₁ ms₂ : List (Message F)} (h : ms₁ = ms₂)
    (d : Derivations sys rom ms₁) : (h ▸ d).height = d.height := by
  subst h; rfl

private theorem castDerivations_rows {sys : System F} {ms₁ ms₂ : List (Message F)} (h : ms₁ = ms₂)
    (d : Derivations sys rom ms₁) : (h ▸ d).rows = d.rows := by
  subst h; rfl

mutual
  /-- Constructively lift a finite `Circuit.Derivation` tree in `source` to a finite
  `Circuit.Derivation` tree in `Depth.system cfg source` for `liftMessage cfg (sccHeight cfg tree) m`. -/
  def liftDerivation (facts : LiftFacts cfg source) :
      {m : Message F} → (tree : Derivation source rom m) →
      GapBudget cfg tree → ExactSlotsBalanced cfg tree →
      Derivation (system cfg source) rom (liftMessage cfg (sccHeight cfg tree) m)
    | m, .table member, _, _ =>
        have hplain : cfg.recursive m.channel = false := facts.mapClaim_plain member
        (liftMessage_plain cfg 0 hplain).symm ▸ .table (facts.source_mapClaim member)
    | _, .node chip row lookup valid children, hgapAll, hexactAll =>
        let tree : Derivation source rom (chip.receive row) := .node chip row lookup valid children
        have hgapPair : GapSlotsOK cfg (sccHeight cfg tree) row.assignment
            (chip.sends.zip (cfg.plan chip.name).slots) (forestSccHeights cfg children) ∧
            ForestGapBudget cfg children := by
          simpa only [GapBudget] using hgapAll
        have hexactPair : ExactSlotsOK cfg (sccHeight cfg tree) row.assignment
            (chip.sends.zip (cfg.plan chip.name).slots) (forestSccHeights cfg children) ∧
            ForestExactSlotsBalanced cfg children := by
          simpa only [ExactSlotsBalanced] using hexactAll
        let plan := cfg.plan chip.name
        let compiled := compileChip cfg.limbs plan chip
        let pairs := chip.sends.zip plan.slots
        let dCaller := sccHeight cfg tree
        let ds := forestSccHeights cfg children
        let b := liftAssignment cfg chip dCaller row.assignment ds
        let row' := Row.ofAssignment compiled.name compiled.numVars b
        have hchip : chip ∈ source.chips := List.mem_of_find?_eq_some lookup
        have hname : chip.name = row.chip := System.findChip_name lookup
        have hformed : chip.wellFormed = true := facts.formed chip hchip
        have hformed' : compiled.wellFormed = true := facts.compileChip_wellFormed hchip
        have hlookup' : (system cfg source).findChip? row'.chip = some compiled := by
          rw [findChip_system]
          change (source.findChip? chip.name).map _ = some compiled
          rw [hname, lookup]
          rfl
        have hagree : ∀ v < chip.numVars, row.assignment v = b v :=
          fun v hv => (liftAssignment_lt cfg chip dCaller row.assignment ds hv).symm
        have hfin' := compiled.finiteAssignment hformed' b rom
        have hvalidB : compiled.ValidAssignment rom b := by
          have hagreeChip := chip.agree
            (fun id mid => hagree id (chip.wellFormed_variables hformed id mid)) rom
          exact hagreeChip.1.mp ⟨valid.2.2.1, valid.2.2.2⟩
        have hvalid' : compiled.ValidRow rom row' :=
          ⟨hformed', Row.ofAssignment_length _ _ _, hfin'.1.mp hvalidB⟩
        have hzip : pairs.map Prod.fst = chip.sends :=
          List.map_fst_zip (facts.length chip hchip).symm.le
        have hpremEq : chip.premises row = (pairs.map Prod.fst).filterMap (enabled row.assignment) := by
          rw [hzip]; rfl
        have hlen : ds.length = ((pairs.map Prod.fst).filterMap (enabled row.assignment)).length := by
          rw [forestSccHeights_length, hpremEq]
        have hinb : ∀ p ∈ pairs, p.1.inBounds chip.numVars = true := by
          intro p hp
          simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hformed
          exact hformed.1.2 p.1 (List.of_mem_zip hp).1
        have hmainEq :
            (mainSends cfg.limbs (.var chip.numVars) (plan.base chip) pairs).filterMap (enabled b) =
              liftMessages cfg (chip.premises row) ds := by
          rw [hpremEq]
          exact mainSends_filterMap_eq cfg (cfg.recursive chip.name) chip.numVars
            (cfg.rank chip.name) dCaller row.assignment b hagree
            (fun hrec => liftAssignment_depth cfg chip dCaller row.assignment ds hrec)
            (plan.base chip) pairs ds hlen
            (fun v hv => liftAssignment_ge_base cfg chip dCaller row.assignment ds hv)
            hinb
            (fun p hp => facts.slotPlain chip hchip p hp)
            (fun p hp kindIs => facts.slotIntra chip hchip p hp kindIs)
            (fun hrec => by
              have hdEq : dCaller = forestSccHeight cfg (cfg.rank chip.name) children := by
                simp [dCaller, tree, sccHeight, hrec]
              rw [hdEq, ← hpremEq]
              exact forest_boundIntra cfg (cfg.rank chip.name) children)
            hexactPair.1 hgapPair.1
        have hranges : ∀ check ∈ (rangeSends cfg.limbs (plan.base chip) pairs).filterMap (enabled b),
            (system cfg source).MapClaim check :=
          rangeSends_mapClaims facts chip.numVars dCaller row.assignment b hagree
            (plan.base chip) pairs ds hlen
            (fun v hv => liftAssignment_ge_base cfg chip dCaller row.assignment ds hv)
            hinb
        have hpremEq' :
            (mainSends cfg.limbs (.var chip.numVars) (plan.base chip) pairs).filterMap (enabled b) ++
              (rangeSends cfg.limbs (plan.base chip) pairs).filterMap (enabled b) =
              compiled.premises row' := by
          rw [← hfin'.2.2]
          simp only [compiled, compileChip, Chip.requirements, List.filterMap_append]
          rfl
        have hconclEq : compiled.receive row' = liftMessage cfg dCaller (chip.receive row) := by
          rw [← hfin'.2.1]
          have hagreeChip := chip.agree
            (fun id mid => hagree id (chip.wellFormed_variables hformed id mid)) rom
          change compiled.conclusion b = liftMessage cfg dCaller (chip.conclusion row.assignment)
          rw [hagreeChip.2.1]
          unfold compiled compileChip Chip.conclusion liftMessage Config.recursive
          simp only [plan]
          cases hrec : (cfg.plan chip.name).recursive with
          | false => simp
          | true =>
              simp only [↓reduceIte, List.map_append, List.map_singleton, WireValue.map]
              have hbd : b chip.numVars = (dCaller : F) :=
                liftAssignment_depth cfg chip dCaller row.assignment ds hrec
              rw [hbd]
        let liftedMain : Derivations (system cfg source) rom
            ((mainSends cfg.limbs (.var chip.numVars) (plan.base chip) pairs).filterMap (enabled b)) :=
          hmainEq.symm ▸ liftDerivations facts children hgapPair.2 hexactPair.2
        let liftedRanges := derivationsOfMapClaims (rom := rom) _ hranges
        let liftedChildren : Derivations (system cfg source) rom (compiled.premises row') :=
          hpremEq' ▸ derivationsAppend liftedMain liftedRanges
        hconclEq ▸ .node compiled row' hlookup' hvalid' liftedChildren

  def liftDerivations (facts : LiftFacts cfg source) :
      {ms : List (Message F)} → (children : Derivations source rom ms) →
      ForestGapBudget cfg children → ForestExactSlotsBalanced cfg children →
      Derivations (system cfg source) rom (liftMessages cfg ms (forestSccHeights cfg children))
    | [], .nil, _, _ => .nil
    | _ :: _, .cons head tail, hg, he =>
        have hgPair : GapBudget cfg head ∧ ForestGapBudget cfg tail := by
          simpa only [ForestGapBudget] using hg
        have hePair : ExactSlotsBalanced cfg head ∧ ForestExactSlotsBalanced cfg tail := by
          simpa only [ForestExactSlotsBalanced] using he
        .cons (liftDerivation facts head hgPair.1 hePair.1)
          (liftDerivations facts tail hgPair.2 hePair.2)
end

mutual
  /-- Constructive lifting preserves derivation tree height exactly (added limb range checks are
  static `MapClaim` leaves of height `0`). -/
  theorem liftDerivation_height (facts : LiftFacts cfg source) :
      ∀ {m : Message F} (tree : Derivation source rom m)
        (hgap : GapBudget cfg tree) (hexact : ExactSlotsBalanced cfg tree),
        (liftDerivation facts tree hgap hexact).height = tree.height
    | _, .table _, _, _ => by
        dsimp only [liftDerivation, sccHeight]
        rw [castDerivation_height]
        rfl
    | _, .node chip row lookup valid children, hgapAll, hexactAll => by
        unfold liftDerivation
        dsimp only
        rw [castDerivation_height]
        simp only [Derivation.height, castDerivations_height, derivationsAppend_height,
          derivationsOfMapClaims_height, Nat.max_zero]
        exact congrArg (· + 1) (liftDerivations_height facts children _ _)

  theorem liftDerivations_height (facts : LiftFacts cfg source) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms)
        (hgap : ForestGapBudget cfg children) (hexact : ForestExactSlotsBalanced cfg children),
        (liftDerivations facts children hgap hexact).height = children.height
    | _, .nil, _, _ => rfl
    | _, .cons head tail, hg, he => by
        change max (liftDerivation facts head _ _).height (liftDerivations facts tail _ _).height =
          max head.height tail.height
        exact congrArg₂ max
          (liftDerivation_height facts head _ _)
          (liftDerivations_height facts tail _ _)
end

mutual
  /-- Constructive lifting preserves the exact number of dynamic rows (added limb range checks
  emit zero rows). -/
  theorem liftDerivation_rows_length (facts : LiftFacts cfg source) :
      ∀ {m : Message F} (tree : Derivation source rom m)
        (hgap : GapBudget cfg tree) (hexact : ExactSlotsBalanced cfg tree),
        (liftDerivation facts tree hgap hexact).rows.length = tree.rows.length
    | _, .table _, _, _ => by
        dsimp only [liftDerivation, sccHeight]
        rw [castDerivation_rows]
        rfl
    | _, .node chip row lookup valid children, hgapAll, hexactAll => by
        unfold liftDerivation
        dsimp only
        rw [castDerivation_rows]
        simp only [Derivation.rows, List.length_cons, castDerivations_rows, derivationsAppend_rows,
          derivationsOfMapClaims_rows, List.append_nil]
        exact congrArg (· + 1) (liftDerivations_rows_length facts children _ _)

  theorem liftDerivations_rows_length (facts : LiftFacts cfg source) :
      ∀ {ms : List (Message F)} (children : Derivations source rom ms)
        (hgap : ForestGapBudget cfg children) (hexact : ForestExactSlotsBalanced cfg children),
        (liftDerivations facts children hgap hexact).rows.length = children.rows.length
    | _, .nil, _, _ => rfl
    | _, .cons head tail, hg, he => by
        change ((liftDerivation facts head _ _).rows ++ (liftDerivations facts tail _ _).rows).length =
          (head.rows ++ tail.rows).length
        rw [List.length_append, List.length_append]
        exact congrArg₂ (· + ·)
          (liftDerivation_rows_length facts head _ _)
          (liftDerivations_rows_length facts tail _ _)
end

end TreeLifting

/-! ## Main completeness theorems (`Depth`) -/

section MainCompleteness

variable [Field F] [DecidableEq F] {cfg : Config} {source : System F} {rom : WireROM F}

/-- General forward completeness from any `LiftFacts` (covers both `Depth.Certified` and
`Depth.Structural.certify`): a finite derivation `tree` satisfying `GapBudget` and
`ExactSlotsBalanced` lifts to `Depth.system cfg source` with identical height and row count. -/
theorem derives_complete_of_liftFacts (facts : LiftFacts cfg source) {root : Message F}
    (tree : Derivation source rom root) (hgap : GapBudget cfg tree)
    (hexact : ExactSlotsBalanced cfg tree) :
    ∃ lifted : Derivation (system cfg source) rom (liftMessage cfg (sccHeight cfg tree) root),
      lifted.height = tree.height ∧ lifted.rows.length = tree.rows.length :=
  ⟨liftDerivation facts tree hgap hexact,
   liftDerivation_height facts tree hgap hexact,
   liftDerivation_rows_length facts tree hgap hexact⟩

/-- Forward completeness for `Depth.Certified`: any finite derivation `tree` whose `maxSccHeight`
fits in `2 ^ cfg.bits` (in particular whenever `tree.height ≤ 2 ^ cfg.bits`) and whose `.exact`
slots are balanced (`ExactSlotsBalanced cfg tree`, automatically discharged by `ExactExclusive`)
lifts to `Depth.system cfg source`. -/
theorem derives_complete (certified : Certified cfg source) {root : Message F}
    (tree : Derivation source rom root) (hbudget : maxSccHeight cfg tree ≤ 2 ^ cfg.bits)
    (hexact : ExactSlotsBalanced cfg tree) :
    Derives (system cfg source) rom (liftMessage cfg (sccHeight cfg tree) root) :=
  ⟨liftDerivation certified.liftFacts tree
    (gapBudget_of_maxSccHeight certified.liftFacts tree hbudget) hexact⟩

/-- Height- and row-count-preserving forward completeness for `Depth.Certified`. -/
theorem derivesBounded_complete_of_tree (certified : Certified cfg source) {root : Message F}
    (tree : Derivation source rom root) (hbudget : maxSccHeight cfg tree ≤ 2 ^ cfg.bits)
    (hexact : ExactSlotsBalanced cfg tree) :
    DerivesBounded (system cfg source) rom tree.height (liftMessage cfg (sccHeight cfg tree) root) :=
  let facts := certified.liftFacts
  let hgap := gapBudget_of_maxSccHeight facts tree hbudget
  ⟨liftDerivation facts tree hgap hexact,
   (liftDerivation_height facts tree hgap hexact).le⟩

/-- Height-bounded forward completeness from `LiftFacts` and `ExactExclusive` (no explicit
derivation tree required by the caller). -/
theorem derivesBounded_complete_of_liftFacts (facts : LiftFacts cfg source) {bound : Nat}
    {root : Message F} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : ExactExclusive cfg source rom)
    (derived : DerivesBounded source rom bound root) :
    ∃ d ≤ bound, DerivesBounded (system cfg source) rom bound (liftMessage cfg d root) := by
  obtain ⟨tree, htree⟩ := derived
  have hgap := gapBudget_of_height facts tree (htree.trans hbound)
  have hexact := exactSlotsBalanced_of_exactExclusive facts hexcl tree
  exact ⟨sccHeight cfg tree, (sccHeight_le_height cfg tree).trans htree,
    liftDerivation facts tree hgap hexact,
    (liftDerivation_height facts tree hgap hexact).le.trans htree⟩

/-- Height-bounded forward completeness for `Depth.Certified` and `ExactExclusive`. -/
theorem derivesBounded_complete (certified : Certified cfg source) {bound : Nat}
    {root : Message F} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : ExactExclusive cfg source rom)
    (derived : DerivesBounded source rom bound root) :
    ∃ d ≤ bound, DerivesBounded (system cfg source) rom bound (liftMessage cfg d root) :=
  derivesBounded_complete_of_liftFacts certified.liftFacts hbound hexcl derived

/-- Unbounded forward completeness when no chip uses `.gap` slots (for instance, all recursion is
exempt or `.exact` with `cfg.limbs = []`). -/
theorem derives_complete_of_noGap (facts : LiftFacts cfg source) (hnoGap : NoGapSlots cfg source)
    (hexcl : ExactExclusive cfg source rom) {root : Message F}
    (derived : Derives source rom root) :
    ∃ d : Nat, Derives (system cfg source) rom (liftMessage cfg d root) := by
  obtain ⟨tree⟩ := derived
  exact ⟨sccHeight cfg tree,
    ⟨liftDerivation facts tree (gapBudget_of_noGapSlots facts hnoGap tree)
      (exactSlotsBalanced_of_exactExclusive facts hexcl tree)⟩⟩

/-- Forward completeness directly from `Physical.Prepared.DepthCertified`. -/
theorem derives_complete_of_depthCertified
    {src : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized src entries}
    {compiled : GenericArtifact specialized}
    {physical : Physical.Prepared compiled.artifact}
    (certified : Physical.Prepared.DepthCertified compiled physical cfg)
    {root : Message F} (tree : Derivation physical.system rom root)
    (hbudget : maxSccHeight cfg tree ≤ 2 ^ cfg.bits)
    (hexact : ExactSlotsBalanced cfg tree) :
    Derives (system cfg physical.system) rom (liftMessage cfg (sccHeight cfg tree) root) :=
  let facts := Structural.certify_liftFacts certified.1
  ⟨liftDerivation facts tree (gapBudget_of_maxSccHeight facts tree hbudget) hexact⟩

/-- Height-bounded forward completeness directly from `Physical.Prepared.DepthCertified` and
`ExactExclusive`. -/
theorem derivesBounded_complete_of_depthCertified
    {src : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized src entries}
    {compiled : GenericArtifact specialized}
    {physical : Physical.Prepared compiled.artifact}
    (certified : Physical.Prepared.DepthCertified compiled physical cfg)
    {bound : Nat} {root : Message F} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : ExactExclusive cfg physical.system rom)
    (derived : DerivesBounded physical.system rom bound root) :
    ∃ d ≤ bound, DerivesBounded (system cfg physical.system) rom bound (liftMessage cfg d root) :=
  derivesBounded_complete_of_liftFacts (Structural.certify_liftFacts certified.1) hbound hexcl
    derived

/-- `checkMemo` completeness over `Depth.system cfg source` from `LiftFacts`, `checkContext`,
`GapBudget`, and `ExactSlotsBalanced`. -/
theorem checkMemo_complete_of_liftFacts (facts : LiftFacts cfg source) {root : Message F}
    (hctx : source.checkContext rom root = .ok ())
    (tree : Derivation source rom root) (hgap : GapBudget cfg tree)
    (hexact : ExactSlotsBalanced cfg tree) :
    ∃ rows, (system cfg source).checkMemo rom (liftMessage cfg (sccHeight cfg tree) root) rows = .ok () := by
  have hctx' := facts.system_checkContext (sccHeight cfg tree) hctx
  have hder : Derives (system cfg source) rom (liftMessage cfg (sccHeight cfg tree) root) :=
    ⟨liftDerivation facts tree hgap hexact⟩
  exact ((system cfg source).checkMemo_derives_iff hctx').mpr hder.memo

/-- `checkMemo` completeness over `Depth.system cfg source` under `Depth.Certified`. -/
theorem checkMemo_complete (certified : Certified cfg source) {root : Message F}
    (hctx : source.checkContext rom root = .ok ())
    (tree : Derivation source rom root) (hbudget : maxSccHeight cfg tree ≤ 2 ^ cfg.bits)
    (hexact : ExactSlotsBalanced cfg tree) :
    ∃ rows, (system cfg source).checkMemo rom (liftMessage cfg (sccHeight cfg tree) root) rows = .ok () :=
  checkMemo_complete_of_liftFacts certified.liftFacts hctx tree
    (gapBudget_of_maxSccHeight certified.liftFacts tree hbudget) hexact

end MainCompleteness

end Aiur.Optimized.Depth

/-! ## Physical pipeline forward completeness (`Physical.Prepared`) -/

namespace Aiur.Optimized.Physical

open Circuit

variable {F : Type} [Field F] [DecidableEq F]

section BoundedForward

private theorem erasure_derivesBounded_forward (source : System F)
    (compatible : Erasure.Compatible source)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WidthROM F} {bound : Nat} {root : Message F}
    (derived : DerivesBounded source (Erasure.typedROM source rom) bound root) :
    DerivesBounded (Erasure.system source) (Erasure.rawROM rom) bound
      (Erasure.message source root) := by
  obtain ⟨tree, hbound⟩ := derived
  have lift : ∀ {m : Message F} (t : Derivation source (Erasure.typedROM source rom) m),
      DerivesBounded (Erasure.system source) (Erasure.rawROM rom) t.height
        (Erasure.message source m) := by
    intro m t
    induction t using Derivation.rec
      (motive_2 := fun ms ts => ∀ q ∈ ms,
        DerivesBounded (Erasure.system source) (Erasure.rawROM rom) ts.height
          (Erasure.message source q)) with
    | node original row found valid children ih =>
        have named := System.findChip_name found
        have dynamicName : Erasure.dynamic source original.name = true := by
          simp [Erasure.dynamic, named, found]
        have conclusion : Erasure.message source (original.receive row) =
            (Erasure.chip source original).receive row := by
          rw [Erasure.chip_receive]; simp [Erasure.message, Chip.receive, dynamicName]
        have hfound' : (Erasure.system source).findChip? row.chip =
            some (Erasure.chip source original) := by simp [found]
        have hvalid' : (Erasure.chip source original).ValidRow (Erasure.rawROM rom) row :=
          (Erasure.chip_validRow source compatible (List.mem_of_find?_eq_some found) rom row).mpr valid
        have hprems : ∀ q ∈ (Erasure.chip source original).premises row,
            DerivesBounded (Erasure.system source) (Erasure.rawROM rom) children.height q := by
          intro q hq
          rw [Erasure.chip_premises] at hq
          obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hq
          exact ih old hold
        obtain ⟨forest, hforest⟩ := derivations_bounded_iff.mpr hprems
        rw [conclusion]
        exact ⟨.node (Erasure.chip source original) row hfound' hvalid' forest,
          Nat.add_le_add_right hforest 1⟩
    | table member =>
        rename_i claim
        have unchanged : Erasure.message source claim = claim := by
          simp [Erasure.message, Erasure.dynamic, separated _ member]
        rw [unchanged]
        exact ⟨.table member, Nat.zero_le _⟩
    | nil =>
        rename_i _ h
        cases h
    | cons _ _ headIH tailIH =>
        rename_i q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact headIH.mono (Nat.le_max_left _ _)
        · exact (tailIH q hq).mono (Nat.le_max_right _ _)
  exact (lift tree).mono hbound

private theorem dedup_derivesBounded_forward {source target : System F}
    {pairs : List (String × String)} {entries : List String}
    (checked : Dedup.Certificate source target pairs entries)
    {rom : WireROM F} {bound : Nat} {root : Message F}
    (derived : DerivesBounded source rom bound root) :
    DerivesBounded target rom bound (root.rename (Dedup.rename pairs)) := by
  obtain ⟨tree, hbound⟩ := derived
  have lift : ∀ {m : Message F} (t : Derivation source rom m),
      DerivesBounded target rom t.height (m.rename (Dedup.rename pairs)) := by
    intro m t
    induction t using Derivation.rec
      (motive_2 := fun ms ts => ∀ q ∈ ms,
        DerivesBounded target rom ts.height (q.rename (Dedup.rename pairs))) with
    | node chip row found valid children ih =>
        let newRow : Row F := { row with chip := Dedup.rename pairs row.chip }
        have selected : target.findChip? newRow.chip = some (chip.rename (Dedup.rename pairs)) := by
          simp [newRow, checked.lookup, found]
        have hvalid' : (chip.rename (Dedup.rename pairs)).ValidRow rom newRow := by
          simpa [newRow] using valid
        have hprems : ∀ q ∈ (chip.rename (Dedup.rename pairs)).premises newRow,
            DerivesBounded target rom children.height q := by
          intro q hq
          simp only [Chip.rename_premises, newRow] at hq
          obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hq
          exact ih old hold
        obtain ⟨forest, hforest⟩ := derivations_bounded_iff.mpr hprems
        have hconcl : (chip.receive row).rename (Dedup.rename pairs) =
            (chip.rename (Dedup.rename pairs)).receive newRow := by
          simp [newRow]
        rw [hconcl]
        exact ⟨.node (chip.rename (Dedup.rename pairs)) newRow selected hvalid' forest,
          Nat.add_le_add_right hforest 1⟩
    | table member =>
        exact ⟨.table ((checked.static_iff _).mpr member), Nat.zero_le _⟩
    | nil =>
        rename_i _ h
        cases h
    | cons _ _ headIH tailIH =>
        rename_i q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact headIH.mono (Nat.le_max_left _ _)
        · exact (tailIH q hq).mono (Nat.le_max_right _ _)
  exact (lift tree).mono hbound

/-- Height-preserving forward transport from `Erasure.typedROM` on `artifact.system` to
`Erasure.rawROM` on `prepared.system`. -/
theorem Prepared.derivesBounded_forward {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {bound : Nat} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : DerivesBounded artifact.system (Erasure.typedROM artifact.system rom) bound root) :
    DerivesBounded prepared.system (Erasure.rawROM rom) bound
      (Erasure.message artifact.system root) := by
  have erased := erasure_derivesBounded_forward artifact.system prepared.compatible
    (table_separated artifact) derived
  have fixed := prepared.merged.certificate.entry_fixed
    (root := Erasure.message artifact.system root) (by simpa using entry)
  have merged := dedup_derivesBounded_forward prepared.merged.certificate erased
  simpa only [fixed, Prepared.system] using merged

/-- Height-preserving forward transport from any typed `WireROM` on `artifact.system` to
`Erasure.rawROM wrom` on `prepared.system`. -/
theorem Prepared.derivesBounded_of_wireROM {artifact : Artifact F} (prepared : Prepared artifact)
    {wireRom : WireROM F} {wrom : WidthROM F}
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {bound : Nat} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : DerivesBounded artifact.system wireRom bound root) :
    DerivesBounded prepared.system (Erasure.rawROM wrom) bound
      (Erasure.message artifact.system root) :=
  prepared.derivesBounded_forward entry
    (Erasure.derivesBounded_of_wireROM artifact.system prepared.compatible sub derived)

/-- Height-preserving forward transport from `ROM.ofHeap` on `artifact.system` to
`Erasure.rawROM (WidthROM.ofHeapEncode ...)` on `prepared.system`. -/
theorem Prepared.derivesBounded_of_ofHeap {artifact : Artifact F} (prepared : Prepared artifact)
    (heap : Heap F) (encode : Nat → F)
    {bound : Nat} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : DerivesBounded artifact.system
      ((ROM.ofHeap heap encode).encode artifact.system.enums) bound root) :
    DerivesBounded prepared.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode artifact.system.enums)) bound
      (Erasure.message artifact.system root) :=
  prepared.derivesBounded_of_wireROM (fun _ _ h => WidthROM.mem_ofWireROM h) entry derived

private theorem Prepared.entry_outside_names {artifact : Artifact F} (prepared : Prepared artifact)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg prepared.system)
    {name : String} (entry : name ∈ artifact.entries)
    {original : Chip F} (found : artifact.system.findChip? name = some original) :
    name ∉ cfg.names := by
  have herased : (Erasure.system artifact.system).findChip? name =
      some (Erasure.chip artifact.system original) := by
    simp [found]
  have hfixed : Dedup.rename prepared.merged.representatives name = name := by
    have h := congrArg Message.channel
      (prepared.merged.certificate.entry_fixed (root := ⟨name, [], ⟨.tuple [], []⟩⟩) entry)
    simpa [Message.rename] using h
  have hphys : prepared.system.findChip? name =
      some ((Erasure.chip artifact.system original).rename
        (Dedup.rename prepared.merged.representatives)) := by
    have h := prepared.merged.certificate.lookup name
    rw [hfixed, herased] at h
    simpa [Prepared.system] using h
  have hmem := List.mem_of_find?_eq_some hphys
  have hname : ((Erasure.chip artifact.system original).rename
      (Dedup.rename prepared.merged.representatives)).name = name :=
    System.findChip_name hphys
  rw [← hname]
  exact facts.chipName _ hmem

/-- `checkContext` holds on `Depth.system cfg prepared.system` for any lifted dynamic erased message
and valid `WidthROM`. -/
theorem Prepared.depth_checkContext {artifact : Artifact F} (prepared : Prepared artifact)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg prepared.system)
    {wrom : WidthROM F} (valid : wrom.Valid)
    {root : Message F} {original : Chip F}
    (found : artifact.system.findChip? root.channel = some original)
    (d : Nat) :
    (Depth.system cfg prepared.system).checkContext (Erasure.rawROM wrom)
      (Depth.liftMessage cfg d (Erasure.message artifact.system root)) = .ok () := by
  have hctx : prepared.system.checkContext (Erasure.rawROM wrom)
      (Erasure.message artifact.system root) = .ok () :=
    System.checkContext_iff.mpr
      ⟨Erasure.message_wellFormed_of_findChip artifact.system prepared.system.enums found,
       Erasure.message_publicArguments_of_findChip artifact.system prepared.system.enums found,
       Erasure.rawROM_valid valid,
       prepared.system_wellFormed⟩
  exact facts.system_checkContext d hctx

end BoundedForward

section EndToEndDepthCompleteness

variable {source : Generic.Source F} {entries : List String}
  {specialized : Generic.Specialized source entries}

/-- End-to-end forward completeness through `Physical.Prepared.DepthCertified`: composes
`Prepared.derivesBounded_of_ofHeap` with `Depth.derivesBounded_complete_of_depthCertified`
to produce a lifted root and derivation on `Depth.system cfg physical.system` (and on any
certified `Grouping.Plan (Depth.system cfg physical.system) id`). -/
theorem Prepared.depth_derives_complete (compiled : GenericArtifact specialized)
    (physical : Prepared compiled.artifact) {cfg : Depth.Config}
    (certified : Prepared.DepthCertified compiled physical cfg)
    (heap : Heap F) (encode : Nat → F)
    {name : String} (entry : name ∈ entries)
    {wires : List (WireValue F)} {output : WireValue F}
    {bound : Nat} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums)))
    (derived : DerivesBounded compiled.system
      ((ROM.ofHeap heap encode).encode compiled.system.enums) bound ⟨name, wires, output⟩) :
    ∃ liftedRoot : Message F,
      Depth.erase cfg liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      (cfg.recursive name = false →
        liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      liftedRoot.channel ∉ cfg.names ∧
      DerivesBounded (Depth.system cfg physical.system)
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
        bound liftedRoot ∧
      Derives (Depth.system cfg physical.system)
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
        liftedRoot ∧
      ∀ (id : String → Except String Nat)
        (plan : Grouping.Plan (Depth.system cfg physical.system) id),
        plan.Derives
          (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
          liftedRoot := by
  have hentry : name ∈ compiled.artifact.entries := by
    simpa only [compiled.valid.entries_eq] using entry
  obtain ⟨original, hfound⟩ := Option.isSome_iff_exists.mp (compiled.valid.entry_chip entry)
  have hphys := physical.derivesBounded_of_ofHeap heap encode hentry derived
  obtain ⟨d, _, hdepth⟩ :=
    Depth.derivesBounded_complete_of_depthCertified certified hbound hexcl hphys
  let liftedRoot := Depth.liftMessage cfg d (Erasure.message compiled.system ⟨name, wires, output⟩)
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hout : name ∉ cfg.names :=
    physical.entry_outside_names hfacts hentry hfound
  refine ⟨liftedRoot, Depth.erase_liftMessage cfg d _, ?_, ?_, hdepth, hdepth.toDerives,
    fun _ plan => plan.derives_complete hdepth.toDerives⟩
  · intro hplain
    exact Depth.liftMessage_plain cfg d (by simpa [Erasure.message_channel] using hplain)
  · simpa [liftedRoot, Depth.liftMessage_channel, Erasure.message_channel] using hout

/-- Unbounded end-to-end forward completeness composing Square 6's `Prepared.derives_of_ofHeap`
directly with `Depth.derives_complete_of_noGap` when `cfg` has no `.gap` slots. -/
theorem Prepared.depth_derives_complete_noGap (compiled : GenericArtifact specialized)
    (physical : Prepared compiled.artifact) {cfg : Depth.Config}
    (certified : Prepared.DepthCertified compiled physical cfg)
    (hnoGap : Depth.NoGapSlots cfg physical.system)
    (heap : Heap F) (encode : Nat → F)
    {name : String} (entry : name ∈ entries)
    {wires : List (WireValue F)} {output : WireValue F}
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums)))
    (derived : Derives compiled.system
      ((ROM.ofHeap heap encode).encode compiled.system.enums) ⟨name, wires, output⟩) :
    ∃ liftedRoot : Message F,
      Depth.erase cfg liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      (cfg.recursive name = false →
        liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      liftedRoot.channel ∉ cfg.names ∧
      Derives (Depth.system cfg physical.system)
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
        liftedRoot ∧
      ∀ (id : String → Except String Nat)
        (plan : Grouping.Plan (Depth.system cfg physical.system) id),
        plan.Derives
          (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
          liftedRoot := by
  have hentry : name ∈ compiled.artifact.entries := by
    simpa only [compiled.valid.entries_eq] using entry
  obtain ⟨original, hfound⟩ := Option.isSome_iff_exists.mp (compiled.valid.entry_chip entry)
  have hphys := (physical.derives_of_ofHeap heap encode hentry derived).2.1
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  obtain ⟨d, hdepth⟩ := Depth.derives_complete_of_noGap hfacts hnoGap hexcl hphys
  let liftedRoot := Depth.liftMessage cfg d (Erasure.message compiled.system ⟨name, wires, output⟩)
  have hout : name ∉ cfg.names :=
    physical.entry_outside_names hfacts hentry hfound
  refine ⟨liftedRoot, Depth.erase_liftMessage cfg d _, ?_, ?_, hdepth,
    fun _ plan => plan.derives_complete hdepth⟩
  · intro hplain
    exact Depth.liftMessage_plain cfg d (by simpa [Erasure.message_channel] using hplain)
  · simpa [liftedRoot, Depth.liftMessage_channel, Erasure.message_channel] using hout

/-- End-to-end `checkMemo` completeness on `Depth.system cfg physical.system` directly from a
bounded `ROM.ofHeap` derivation on `compiled.system` and `Physical.Prepared.DepthCertified`. -/
theorem Prepared.depth_checkMemo_complete (compiled : GenericArtifact specialized)
    (physical : Prepared compiled.artifact) {cfg : Depth.Config}
    (certified : Prepared.DepthCertified compiled physical cfg)
    (heap : Heap F) (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {name : String} (entry : name ∈ entries)
    {wires : List (WireValue F)} {output : WireValue F}
    {bound : Nat} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums)))
    (derived : DerivesBounded compiled.system
      ((ROM.ofHeap heap encode).encode compiled.system.enums) bound ⟨name, wires, output⟩) :
    ∃ (liftedRoot : Message F) (rows : List (WeightedRow F)),
      Depth.erase cfg liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      (cfg.recursive name = false →
        liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      liftedRoot.channel ∉ cfg.names ∧
      (Depth.system cfg physical.system).checkMemo
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
        liftedRoot rows = .ok () := by
  have hentry : name ∈ compiled.artifact.entries := by
    simpa only [compiled.valid.entries_eq] using entry
  obtain ⟨original, hfound⟩ := Option.isSome_iff_exists.mp (compiled.valid.entry_chip entry)
  have hphys := physical.derivesBounded_of_ofHeap heap encode hentry derived
  obtain ⟨d, _, hdepth⟩ :=
    Depth.derivesBounded_complete_of_depthCertified certified hbound hexcl hphys
  let wrom := WidthROM.ofHeapEncode heap encode compiled.system.enums
  let liftedRoot := Depth.liftMessage cfg d (Erasure.message compiled.system ⟨name, wires, output⟩)
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hctx := physical.depth_checkContext hfacts (root := ⟨name, wires, output⟩)
    (WidthROM.ofHeapEncode_valid heap encode compiled.system.enums distinct) hfound d
  obtain ⟨rows, hcheck⟩ := ((Depth.system cfg physical.system).checkMemo_derives_iff hctx).mpr
    hdepth.toDerives.memo
  have hout : name ∉ cfg.names :=
    physical.entry_outside_names hfacts hentry hfound
  refine ⟨liftedRoot, rows, Depth.erase_liftMessage cfg d _, ?_, ?_, hcheck⟩
  · intro hplain
    exact Depth.liftMessage_plain cfg d (by simpa [Erasure.message_channel] using hplain)
  · simpa [liftedRoot, Depth.liftMessage_channel, Erasure.message_channel] using hout

end EndToEndDepthCompleteness

end Aiur.Optimized.Physical

/-! ## Axiom audit -/

section AxiomAudit

/-- info: 'Aiur.Optimized.Depth.erase_liftMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.erase_liftMessage

/-- info: 'Aiur.Optimized.Depth.gapExpr_denote_of_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.gapExpr_denote_of_limbs

/-- info: 'Aiur.Optimized.Depth.LiftFacts.rangeMapClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.LiftFacts.rangeMapClaim

/-- info: 'Aiur.Optimized.Depth.system_checkContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.system_checkContext

/-- info: 'Aiur.Optimized.Depth.system_checkContext_of_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.system_checkContext_of_structural

/-- info: 'Aiur.Optimized.Depth.liftDerivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.liftDerivation

/-- info: 'Aiur.Optimized.Depth.liftDerivation_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.liftDerivation_height

/-- info: 'Aiur.Optimized.Depth.liftDerivation_rows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.liftDerivation_rows_length

/-- info: 'Aiur.Optimized.Depth.derives_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derives_complete

/-- info: 'Aiur.Optimized.Depth.derivesBounded_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derivesBounded_complete

/-- info: 'Aiur.Optimized.Depth.derives_complete_of_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derives_complete_of_depthCertified

/-- info: 'Aiur.Optimized.Depth.derivesBounded_complete_of_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.derivesBounded_complete_of_depthCertified

/-- info: 'Aiur.Optimized.Depth.checkMemo_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Depth.checkMemo_complete

/-- info: 'Aiur.Optimized.Physical.Prepared.depth_derives_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.depth_derives_complete

/-- info: 'Aiur.Optimized.Physical.Prepared.depth_derives_complete_noGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.depth_derives_complete_noGap

/-- info: 'Aiur.Optimized.Physical.Prepared.depth_checkMemo_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.depth_checkMemo_complete

end AxiomAudit

import Aiur.Circuit.Erasure
import Aiur.Optimized.NativeCorrectness

namespace Aiur.Optimized.Physical

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- The shape a map's claims and calls carry: the declared parameter and result
types with their layout widths. -/
def mapShape (system : System F) (map : MapDecl) : List (Ty × Nat) × (Ty × Nat) :=
  (map.params.map fun param => (param.2, width param.2), (map.result, width map.result))
where width (type : Ty) : Nat := ((system.enums.layout type).toOption.map Layout.width).getD 0

/-- Every map claim has the shape of a map declared under its channel, and every
call to a declared map has that map's shape. Calls to chips are covered by
`Erasure.Compatible`; type erasure leaves map calls typed. -/
def MapShaped (system : System F) : Prop :=
  (∀ claim ∈ system.mapClaims, ∃ map ∈ system.maps,
    map.name = claim.channel ∧ Erasure.messageShape claim = mapShape system map) ∧
  (∀ c ∈ system.chips, ∀ call ∈ c.sends, ∀ map ∈ system.maps, map.name = call.channel →
    (call.args.map Erasure.shape, Erasure.shape call.result) = mapShape system map)

private theorem shape_of_encode {system : System F} {value : Value F} {wire : WireValue F}
    (henc : value.encode system.enums = some wire) :
    Erasure.shape wire = (value.type, ((system.enums.layout value.type).toOption.map Layout.width).getD 0) := by
  obtain ⟨_, hty, layout, hlay, hlen⟩ := Value.encode_spec henc
  have hsz : wire.words.length = layout.width := Layout.encode_length hlen
  simp only [Erasure.shape, hty, hlay, Except.toOption, Option.map_some, Option.getD_some, hsz]

private theorem map_shape_of_mapM_encode {system : System F} :
    ∀ {cs : List (Constant F)} {ws : List (WireValue F)},
      cs.mapM (fun v => v.toValue.encode system.enums) = some ws →
      ws.map Erasure.shape =
        (cs.map Value.type).map fun t => (t, ((system.enums.layout t).toOption.map Layout.width).getD 0)
  | [], ws, hmap => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at hmap
      subst hmap; rfl
  | c :: cs, ws, hmap => by
      cases hc : c.toValue.encode system.enums with
      | none => simp [List.mapM_cons, hc, bind, Option.bind] at hmap
      | some w =>
        cases hcs : cs.mapM (fun v => v.toValue.encode system.enums) with
        | none => simp [List.mapM_cons, hc, hcs, bind, Option.bind] at hmap
        | some ws' =>
          simp only [List.mapM_cons, hc, hcs, bind, Option.bind, pure, Option.some.injEq] at hmap
          subst hmap
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, map_shape_of_mapM_encode hcs⟩
          simpa only [Constant.toValue_type] using shape_of_encode (system := system) hc

private def tablesWellTyped (system : System F) : Bool :=
  system.tables.all (fun t => t.rows.all (fun r => decide (r.type = t.rowType))) &&
  system.maps.all fun map =>
    match system.tables.find? (·.name == map.input), system.tables.find? (·.name == map.output) with
    | some inputs, some outputs =>
        decide (inputs.rowType = .tuple (map.params.map Prod.snd)) &&
        decide (outputs.rowType = map.result)
    | _, _ => true

private theorem mapClaims_shaped_of_tablesWellTyped {system : System F}
    (htab : tablesWellTyped system = true) :
    ∀ claim ∈ system.mapClaims, ∃ map ∈ system.maps,
      map.name = claim.channel ∧ Erasure.messageShape claim = mapShape system map := by
  simp only [tablesWellTyped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htab
  obtain ⟨hrows, hmaps⟩ := htab
  intro claim hclaim
  unfold System.mapClaims at hclaim
  obtain ⟨map, hmap, hcl⟩ := List.mem_flatMap.mp hclaim
  obtain ⟨entry, hentry, henc⟩ := List.mem_filterMap.mp hcl
  unfold Program.mapEntries at hentry
  obtain ⟨⟨inp, out⟩, hpair, hp⟩ := List.mem_filterMap.mp hentry
  cases inp with
  | tuple args =>
      simp only [Option.some.injEq] at hp
      subst hp
      unfold Program.mapRows Program.findTable? at hpair
      have hmapSpec := hmaps map hmap
      cases hIn : system.tables.find? (·.name == map.input) with
      | none => simp [hIn] at hpair
      | some inputs =>
        cases hOut : system.tables.find? (·.name == map.output) with
        | none => simp [hIn, hOut] at hpair
        | some outputs =>
          simp only [hIn, hOut] at hpair hmapSpec
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmapSpec
          obtain ⟨hInTy, hOutTy⟩ := hmapSpec
          have hInTbl : inputs ∈ system.tables := List.mem_of_find?_eq_some hIn
          have hOutTbl : outputs ∈ system.tables := List.mem_of_find?_eq_some hOut
          have hInMem : Value.tuple args ∈ inputs.rows := (List.of_mem_zip hpair).1
          have hOutMem : out ∈ outputs.rows := (List.of_mem_zip hpair).2
          have hArgTys : args.map Value.type = map.params.map Prod.snd := by
            have h := (hrows inputs hInTbl (.tuple args) hInMem).trans hInTy
            simp only [Value.type] at h
            exact Ty.tuple.inj h
          have hResTy : out.type = map.result :=
            (hrows outputs hOutTbl out hOutMem).trans hOutTy
          unfold encodeMapEntry at henc
          simp only [bind, Option.bind] at henc
          cases hwArgs : args.mapM (fun (value : Constant F) => (Constant.toValue value).encode system.enums) with
          | none => simp [hwArgs] at henc
          | some wArgs =>
            simp only [hwArgs] at henc
            cases hwRes : (Constant.toValue out).encode system.enums with
            | none => simp [hwRes] at henc
            | some wRes =>
              simp only [hwRes, pure, Option.some.injEq] at henc
              subst henc
              refine ⟨map, hmap, rfl, ?_⟩
              have hArgsShape := map_shape_of_mapM_encode (system := system) hwArgs
              rw [hArgTys, List.map_map] at hArgsShape
              simp only [Function.comp_def] at hArgsShape
              have hResShape := shape_of_encode (system := system) hwRes
              rw [Constant.toValue_type, hResTy] at hResShape
              simp only [Erasure.messageShape, mapShape, mapShape.width]
              exact Prod.ext hArgsShape hResShape
  | field _ | ptr _ _ | construct _ _ _ => simp at hp

private def mapShapeTable (system : System F) : List (MapDecl × (List (Ty × Nat) × (Ty × Nat))) :=
  system.maps.map fun m => (m, mapShape system m)

private def mapCallsShaped (system : System F) : Bool :=
  let table := mapShapeTable system
  system.chips.all fun c =>
    c.sends.all fun call =>
      table.all fun p =>
        !(p.1.name == call.channel) ||
          decide ((call.args.map Erasure.shape, Erasure.shape call.result) = p.2)

private theorem mapCallsShaped_iff (system : System F) :
    mapCallsShaped system = true ↔
      ∀ c ∈ system.chips, ∀ call ∈ c.sends, ∀ map ∈ system.maps, map.name = call.channel →
        (call.args.map Erasure.shape, Erasure.shape call.result) = mapShape system map := by
  simp only [mapCallsShaped, mapShapeTable, List.all_map, Function.comp_def, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor
  · intro h c hc call hcall map hmap hch
    rcases h c hc call hcall map hmap with hne | heq
    · exact absurd hch hne
    · exact heq
  · intro h c hc call hcall map hmap
    by_cases hch : map.name = call.channel
    · exact Or.inr (h c hc call hcall map hmap hch)
    · exact Or.inl hch

/-- Fast decidable instance for `MapShaped` that checks table row types directly
and precomputes `mapShape` once per declared map, avoiding materializing hundreds
of thousands of encoded `mapClaims` messages on byte-pair tables. -/
instance (system : System F) : Decidable (MapShaped system) := by
  letI : Decidable (∀ claim ∈ system.mapClaims, ∃ map ∈ system.maps,
      map.name = claim.channel ∧ Erasure.messageShape claim = mapShape system map) :=
    if htab : tablesWellTyped system = true then
      isTrue (mapClaims_shaped_of_tablesWellTyped htab)
    else
      inferInstance
  letI : Decidable (∀ c ∈ system.chips, ∀ call ∈ c.sends, ∀ map ∈ system.maps,
      map.name = call.channel →
      (call.args.map Erasure.shape, Erasure.shape call.result) = mapShape system map) :=
    decidable_of_iff (mapCallsShaped system = true) (mapCallsShaped_iff system)
  unfold MapShaped
  infer_instance

/-- Erase static interfaces, then reuse the certified recursive partitioning
pass. The original typed artifact remains the source-level proof interface. -/
structure Prepared (artifact : Artifact F) where
  compatible : Erasure.Compatible artifact.system
  merged : Dedup.CheckedResult (Erasure.system artifact.system) artifact.entries
  /-- Every merged chip is the renamed erased chip of the same name. The
  deduplication certificate pins only the chips that renaming reaches; this
  pins the rest, so static facts of the erased chips carry over to all of them. -/
  faithful : ∀ chip ∈ merged.system.chips,
    ((Erasure.system artifact.system).findChip? chip.name).map
      (Chip.rename (Dedup.rename merged.representatives)) = some chip
  mapShaped : MapShaped artifact.system

def prepare (artifact : Artifact F) : Except String (Prepared artifact) := do
  if compatible : Erasure.Compatible artifact.system then
    let source := Erasure.system artifact.system
    let merged ← if artifact.config.deduplicate then Dedup.run source artifact.entries
      else Dedup.certify source artifact.entries (Dedup.identity source)
    let srcMap := Erasure.buildChipMap source.chips
    let renameFn := Chip.rename (Dedup.rename merged.representatives)
    if hfaithful : merged.system.chips.all (fun chip =>
        decide ((srcMap[chip.name]?).map renameFn = some chip)) then
      have faithful : ∀ chip ∈ merged.system.chips,
          (source.findChip? chip.name).map (Chip.rename (Dedup.rename merged.representatives)) = some chip := by
        intro chip hmem
        have hok := of_decide_eq_true (List.all_eq_true.mp hfaithful chip hmem)
        simpa only [srcMap, Erasure.buildChipMap_getElem?, System.findChip?, renameFn] using hok
      if mapShaped : MapShaped artifact.system then
        return ⟨compatible, merged, faithful, mapShaped⟩
      else throw "map claims or map calls differ from their declared shapes"
    else throw "deduplicated chips are not renamed source chips"
  else throw "physical circuit interfaces failed their type-erasure certificate"

def Prepared.system {artifact : Artifact F} (prepared : Prepared artifact) : Circuit.System F :=
  prepared.merged.system

def Prepared.representative {artifact : Artifact F} (prepared : Prepared artifact) (name : String) : String :=
  Dedup.rename prepared.merged.representatives (Dedup.rename artifact.representatives name)

/-- Fixed tables retain their existing channels and typed proof interface. -/
theorem table_separated (artifact : Artifact F) (claim : Message F)
    (member : artifact.system.MapClaim claim) : artifact.system.findChip? claim.channel = none := by
  have oldMember : artifact.unmerged.MapClaim claim := by
    simpa only [System.MapClaim, artifact.deduplication.2.2.2.1] using member
  have absent := artifact.deduplication.2.2.2.2.1 claim oldMember
  have found := artifact.deduplication.lookup claim.channel
  simpa only [artifact.deduplication.outside absent, absent, Option.map_none] using found

theorem Prepared.derives_iff {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (signed : Erasure.Signed artifact.system root) :
    Derives artifact.system (Erasure.typedROM artifact.system rom) root ↔
      Derives prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root) := by
  rw [Erasure.derives_iff artifact.system prepared.compatible (table_separated artifact) signed]
  have fixed := prepared.merged.certificate.entry_fixed
    (root := Erasure.message artifact.system root) (by simpa using entry)
  simpa only [fixed, Prepared.system] using prepared.merged.certificate.derives_iff
    (rom := Erasure.rawROM rom) (root := Erasure.message artifact.system root)

theorem Prepared.acyclic_iff {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (signed : Erasure.Signed artifact.system root) :
    (∃ graph : MemoDerivation artifact.system (Erasure.typedROM artifact.system rom) root, graph.Acyclic) ↔
      (∃ graph : MemoDerivation prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root),
        graph.Acyclic) := by
  rw [← derives_iff_acyclic_memo, ← derives_iff_acyclic_memo]
  exact prepared.derives_iff entry signed

/-- Source soundness includes type-erased merging. Canonicality is still
established by entry/hint constraints and the existing provenance induction.
`signed` specifies the public claim's static interface, without checking values. -/
theorem Prepared.entry_sound {program : Program F} {entries : List String} {config : Config}
    {artifact : Artifact F} (compiled : compile program entries config = .ok artifact)
    (prepared : Prepared artifact) {rom : WidthROM F} (valid : rom.Valid)
    {root : Message F} (entry : root.channel ∈ entries)
    (signed : Erasure.Signed artifact.system root) (free : root.PublicArguments program.enums)
    (derived : Derives prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root)) :
    root.Evaluates program (Erasure.typedROM artifact.system rom) := by
  apply compiler_entry_sound compiled entry
    (rom.toWireROM_valid valid _ _) free
  exact (prepared.derives_iff (by simpa only [(compile_stages compiled).2.2.1] using entry) signed).mpr derived

theorem Prepared.memo_entry_sound {program : Program F} {entries : List String} {config : Config}
    {artifact : Artifact F} (compiled : compile program entries config = .ok artifact)
    (prepared : Prepared artifact) {rom : WidthROM F} (valid : rom.Valid)
    {root : Message F} (entry : root.channel ∈ entries)
    (signed : Erasure.Signed artifact.system root) (free : root.PublicArguments program.enums)
    (graph : MemoDerivation prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root))
    (acyclic : graph.Acyclic) : root.Evaluates program (Erasure.typedROM artifact.system rom) :=
  prepared.entry_sound compiled valid entry signed free (graph.derives_of_acyclic acyclic)

/-- The reference compiler and the physical merged circuits accept the same
finite entry derivations over the corresponding views of width-local ROM. -/
theorem Prepared.reference_derives_iff {program : Program F} {entries : List String} {config : Config}
    {artifact : Artifact F} {reference : Circuit.System F}
    (original : Circuit.compile program = .ok reference)
    (compiled : compile program entries config = .ok artifact) (prepared : Prepared artifact)
    {rom : WidthROM F} (valid : rom.Valid) {root : Message F} (entry : root.channel ∈ entries)
    (signed : Erasure.Signed artifact.system root) (free : root.PublicArguments program.enums) :
    Derives reference (Erasure.typedROM artifact.system rom) root ↔
      Derives prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root) :=
  (Optimized.reference_derives_iff original compiled entry (rom.toWireROM_valid valid _ _) free).trans
    (prepared.derives_iff (by simpa only [(compile_stages compiled).2.2.1] using entry) signed)

/-- Compose physical merging with specialization, inlining, compilation, and
heap realization, reaching the independent source evaluation predicate. -/
theorem Prepared.native_heap_sound {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries} (compiled : GenericArtifact specialized)
    (prepared : Prepared compiled.artifact) {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    (derived : Derives prepared.system (Erasure.rawROM rom)
      (Erasure.message compiled.system ⟨name, wires, output⟩))
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums) heap value result :=
  compiled.heap_sound entry (rom.toWireROM_valid valid _ _)
    ((prepared.derives_iff (by simpa only [(compile_stages compiled.compiled).2.2.1] using entry) signed).mpr derived)
    arguments decoded

/-- Height-preserving backward transport of a physical derivation to the typed artifact system. -/
theorem Prepared.derives_bounded_backward {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {bound : Nat} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (signed : Erasure.Signed artifact.system root)
    (derived : DerivesBounded prepared.system (Erasure.rawROM rom) bound
      (Erasure.message artifact.system root)) :
    DerivesBounded artifact.system (Erasure.typedROM artifact.system rom) bound root := by
  have fixed := prepared.merged.certificate.entry_fixed
    (root := Erasure.message artifact.system root) (by simpa using entry)
  exact Erasure.derives_bounded_backward artifact.system prepared.compatible
    (table_separated artifact) signed
    (prepared.merged.certificate.derives_bounded_backward (by simpa only [fixed, Prepared.system] using derived))

/-- Height-bounded counterpart of `Prepared.native_heap_sound`. -/
theorem Prepared.native_heap_sound_bounded {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries} (compiled : GenericArtifact specialized)
    (prepared : Prepared compiled.artifact) {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Value F} {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    (derived : DerivesBounded prepared.system (Erasure.rawROM rom) bound
      (Erasure.message compiled.system ⟨name, wires, output⟩))
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums) heap value result :=
  compiled.heap_sound_bounded entry (rom.toWireROM_valid valid _ _)
    (prepared.derives_bounded_backward
      (by simpa only [(compile_stages compiled.compiled).2.2.1] using entry) signed derived)
    arguments decoded

def Prepared.checkMemo {artifact : Artifact F} (prepared : Prepared artifact)
    (rom : WidthROM F) (root : Message F) (rows : List (WeightedRow F)) : Except String Unit := do
  unless artifact.entries.contains root.channel do throw s!"unselected entrypoint {root.channel}"
  -- The schema is public/static. Canonical enum checks remain in the circuit.
  let some original := artifact.system.findChip? root.channel | throw "missing entrypoint circuit"
  unless Erasure.messageShape root == Erasure.signature original do throw "wrong entrypoint signature"
  (prepared.system.checkMemo (Erasure.rawROM rom) (Erasure.message artifact.system root) rows).mapError reprStr

end Aiur.Optimized.Physical

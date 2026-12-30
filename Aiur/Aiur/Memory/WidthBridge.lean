import Aiur.Memory.Partition
import Aiur.Memory.WireEncoding
import Aiur.Memory.Encoding
import Aiur.Circuit.Erasure
import Aiur.Circuit.CheckerContext
import Aiur.Optimized.Physical
import Aiur.Optimized.Grouping.Plan

/-!
# WidthROM Forward Bridge (`WidthBridge`)

Bridges typed `WireROM` / heap-encoded `ROM.ofHeap` derivations from the compiler's
forward completeness theorems to the physical width-indexed `WidthROM` / `Erasure.typedROM` /
`Erasure.rawROM` / `Physical.Prepared` / `Grouping.Plan` boundary:

1. `WidthROM.ofWireROM`, `WidthROM.ofHeapEncode`, and their membership, validity, and
   decoded-inclusion theorems (`mem_ofWireROM`, `ofWireROM_valid_of_addr_functional`,
   `ofHeapEncode_valid`, `decode_toWireROM_mem_of_encode`, `decode_typedROM_mem_of_ofHeap`).
2. `Circuit.Erasure` forward transport from an arbitrary `WireROM` (or `ROM.ofHeap`) to
   `Erasure.typedROM` (`derives_of_wireROM`, `derivesBounded_of_wireROM`, `derives_of_ofHeap`,
   `derivesBounded_of_ofHeap`), `Signed` extraction (`signed_of_derives`), and unconditional
   `WellFormed` / `PublicArguments` of erased flat messages (`pack_decode`, `pack_pointerFree`,
   `flatten_wellFormed`, `flatten_publicArguments`).
3. `Optimized.Physical.Prepared` `Signed`-free forward transport (`Prepared.derives_forward`,
   `Prepared.derives_of_wireROM`, `Prepared.derives_of_ofHeap`) to both `prepared.system` and
   any certified `Grouping.Plan prepared.system id`, plus full `Prepared.checkMemo` completeness
   (`Prepared.checkMemo_complete_of_derives`, `Prepared.checkMemo_of_wireROM`,
   `Prepared.checkMemo_of_ofHeap`, and `ArtifactValid` variants).
-/

namespace Aiur.WidthROM

/-- Strip nominal types from a typed `WireROM`, retaining each entry's address and raw field words. -/
def ofWireROM {F : Type} (rom : WireROM F) : WidthROM F :=
  ⟨rom.entries.map fun (a, w) => (a, w.words)⟩

/-- Construct the physical `WidthROM` directly from an allocated heap and address map. -/
def ofHeapEncode {F : Type} [NatCast F] [Zero F] (heap : Heap F) (encode : Nat → F)
    (enums : Declarations) : WidthROM F :=
  ofWireROM ((ROM.ofHeap heap encode).encode enums)

theorem mem_ofWireROM {F : Type} {rom : WireROM F} {a : F} {w : WireValue F}
    (h : (a, w) ∈ rom.entries) : (a, w.words) ∈ (ofWireROM rom).entries :=
  List.mem_map.mpr ⟨(a, w), h, rfl⟩

/-- Any address-functional `WireROM` yields a valid `WidthROM` (even stronger than width-local
uniqueness). -/
theorem ofWireROM_valid_of_addr_functional {F : Type} {rom : WireROM F}
    (functional : ∀ a₁ w₁ a₂ w₂,
      (a₁, w₁) ∈ rom.entries → (a₂, w₂) ∈ rom.entries → a₁ = a₂ → w₁ = w₂) :
    (ofWireROM rom).Valid := by
  rintro ⟨a₁, ws₁⟩ h₁ ⟨a₂, ws₂⟩ h₂ haddr _
  obtain ⟨⟨b₁, w₁⟩, hm₁, heq₁⟩ := List.mem_map.mp h₁
  obtain ⟨⟨b₂, w₂⟩, hm₂, heq₂⟩ := List.mem_map.mp h₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
  exact congrArg WireValue.words (functional b₁ w₁ b₂ w₂ hm₁ hm₂ haddr)

/-- Distinct heap addresses produce a valid `WidthROM` regardless of nominal type erasure:
every entry comes from a unique heap index `i < heap.length` and deterministic `Value.encode`. -/
theorem ofHeapEncode_valid {F : Type} [NatCast F] [Zero F]
    (heap : Heap F) (encode : Nat → F) (enums : Declarations)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    (ofHeapEncode heap encode enums).Valid := by
  apply ofWireROM_valid_of_addr_functional
  intro a₁ w₁ a₂ w₂ h₁ h₂ haddr
  obtain ⟨⟨b₁, v₁⟩, hm₁, he₁⟩ := List.mem_filterMap.mp h₁
  obtain ⟨⟨b₂, v₂⟩, hm₂, he₂⟩ := List.mem_filterMap.mp h₂
  obtain ⟨w₁', hw₁, hp₁⟩ := Option.map_eq_some_iff.mp he₁
  obtain ⟨w₂', hw₂, hp₂⟩ := Option.map_eq_some_iff.mp he₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm₁
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
  have hij : i = j := Fin.ext (distinct i j i.isLt j.isLt haddr)
  subst hij
  rw [hw₁] at hw₂
  exact Option.some.inj hw₂

/-- Every decoded entry of `rom.encode decls` whose type is listed in `types` survives stripping to
`WidthROM` and re-expanding via `toWireROM`. -/
theorem decode_toWireROM_mem_of_encode {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    {decls : Declarations} {rom : ROM F} {types : List Ty}
    {a : F} {v : Value F}
    (hmem : (a, v) ∈ ((rom.encode decls).decode decls).entries)
    (htype : v.type ∈ types) :
    (a, v) ∈ (((ofWireROM (rom.encode decls)).toWireROM decls types).decode decls).entries := by
  obtain ⟨wire, hwire, hdec⟩ := WireROM.mem_decode.mp hmem
  obtain ⟨⟨b, val⟩, _, henc⟩ := List.mem_filterMap.mp hwire
  obtain ⟨w', hw', hpair⟩ := Option.map_eq_some_iff.mp henc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨layout, hlay, hlen⟩ := Value.encode_sized hw'
  have hty : w'.type = v.type := (WireValue.decode_spec hdec).1.symm
  refine WireROM.mem_decode.mpr ⟨w', ?_, hdec⟩
  refine mem_toWireROM.mpr ⟨mem_ofWireROM hwire, hty ▸ htype, ?_⟩
  simp only [hlay, Except.toOption, Option.map_some, hlen]

/-- Specialization of `decode_toWireROM_mem_of_encode` to `ROM.ofHeap` and `ofHeapEncode`. -/
theorem decode_typedROM_mem_of_ofHeap {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    {decls : Declarations} {heap : Heap F} {encode : Nat → F} {types : List Ty}
    {a : F} {v : Value F}
    (hmem : (a, v) ∈ (((ROM.ofHeap heap encode).encode decls).decode decls).entries)
    (htype : v.type ∈ types) :
    (a, v) ∈ (((ofHeapEncode heap encode decls).toWireROM decls types).decode decls).entries :=
  decode_toWireROM_mem_of_encode hmem htype

end Aiur.WidthROM

namespace Aiur.Circuit.Erasure

section WireROMTransport

/-- Local row validity transports from any typed `WireROM` to `Erasure.typedROM source wrom`
whenever `wrom` contains every raw word payload of `wireRom`. -/
theorem chip_validRow_of_wireROM {F : Type} [Field F]
    (source : System F) (compatible : Compatible source)
    {original : Chip F} (member : original ∈ source.chips)
    {wireRom : WireROM F} {wrom : WidthROM F}
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {row : Row F} (valid : original.ValidRow wireRom row) :
    original.ValidRow (typedROM source wrom) row := by
  refine ⟨valid.1, valid.2.1, valid.2.2.1, ?_⟩
  intro lookup lookupMember enabled
  have memWire := valid.2.2.2 lookup lookupMember enabled
  have memWrom := sub _ _ memWire
  have typeMem : lookup.value.type ∈ memoryTypes source :=
    List.mem_flatMap.mpr ⟨original, member, List.mem_map.mpr ⟨lookup, lookupMember, rfl⟩⟩
  have sized := compatible.2 original member lookup lookupMember
  refine WidthROM.mem_toWireROM.mpr ⟨memWrom, typeMem, ?_⟩
  simpa [WireValue.map, List.length_map] using sized

mutual
  private def liftDerivation {F : Type} [Field F] [DecidableEq F]
      (source : System F) (compatible : Compatible source)
      {wireRom : WireROM F} {wrom : WidthROM F}
      (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries) :
      {m : Message F} → Derivation source wireRom m → Derivation source (typedROM source wrom) m
    | _, .node original row found valid children =>
        .node original row found
          (chip_validRow_of_wireROM source compatible (List.mem_of_find?_eq_some found) sub valid)
          (liftDerivations source compatible sub children)
    | _, .table member => .table member

  private def liftDerivations {F : Type} [Field F] [DecidableEq F]
      (source : System F) (compatible : Compatible source)
      {wireRom : WireROM F} {wrom : WidthROM F}
      (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries) :
      {ms : List (Message F)} → Derivations source wireRom ms →
        Derivations source (typedROM source wrom) ms
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (liftDerivation source compatible sub head)
          (liftDerivations source compatible sub tail)
end

mutual
  private theorem liftDerivation_height {F : Type} [Field F] [DecidableEq F]
      (source : System F) (compatible : Compatible source)
      {wireRom : WireROM F} {wrom : WidthROM F}
      (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries) :
      {m : Message F} → (tree : Derivation source wireRom m) →
        (liftDerivation source compatible sub tree).height = tree.height
    | _, .node _ _ _ _ children =>
        congrArg (· + 1) (liftDerivations_height source compatible sub children)
    | _, .table _ => rfl

  private theorem liftDerivations_height {F : Type} [Field F] [DecidableEq F]
      (source : System F) (compatible : Compatible source)
      {wireRom : WireROM F} {wrom : WidthROM F}
      (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries) :
      {ms : List (Message F)} → (forest : Derivations source wireRom ms) →
        (liftDerivations source compatible sub forest).height = forest.height
    | _, .nil => rfl
    | _, .cons head tail =>
        congrArg₂ max
          (liftDerivation_height source compatible sub head)
          (liftDerivations_height source compatible sub tail)
end

/-- Transport a closed derivation over a typed `WireROM` into `Erasure.typedROM source wrom`. -/
theorem derives_of_wireROM {F : Type} [Field F] [DecidableEq F]
    (source : System F) (compatible : Compatible source)
    {wireRom : WireROM F} {wrom : WidthROM F}
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {root : Message F}
    (derived : Derives source wireRom root) :
    Derives source (typedROM source wrom) root := by
  obtain ⟨tree⟩ := derived
  exact ⟨liftDerivation source compatible sub tree⟩

/-- Height-preserving transport of a bounded derivation from a typed `WireROM` to `Erasure.typedROM`. -/
theorem derivesBounded_of_wireROM {F : Type} [Field F] [DecidableEq F]
    (source : System F) (compatible : Compatible source)
    {wireRom : WireROM F} {wrom : WidthROM F}
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {bound : Nat} {root : Message F}
    (derived : DerivesBounded source wireRom bound root) :
    DerivesBounded source (typedROM source wrom) bound root := by
  obtain ⟨tree, hbound⟩ := derived
  exact ⟨liftDerivation source compatible sub tree,
    by rw [liftDerivation_height]; exact hbound⟩

/-- Specialization of `derives_of_wireROM` to the canonical heap-encoded ROM. -/
theorem derives_of_ofHeap {F : Type} [Field F] [DecidableEq F]
    (source : System F) (compatible : Compatible source)
    (heap : Heap F) (encode : Nat → F)
    {root : Message F}
    (derived : Derives source ((ROM.ofHeap heap encode).encode source.enums) root) :
    Derives source (typedROM source (WidthROM.ofHeapEncode heap encode source.enums)) root :=
  derives_of_wireROM source compatible (fun _ _ h => WidthROM.mem_ofWireROM h) derived

/-- Height-preserving specialization of `derivesBounded_of_wireROM` to the canonical heap-encoded ROM. -/
theorem derivesBounded_of_ofHeap {F : Type} [Field F] [DecidableEq F]
    (source : System F) (compatible : Compatible source)
    (heap : Heap F) (encode : Nat → F)
    {bound : Nat} {root : Message F}
    (derived : DerivesBounded source ((ROM.ofHeap heap encode).encode source.enums) bound root) :
    DerivesBounded source (typedROM source (WidthROM.ofHeapEncode heap encode source.enums))
      bound root :=
  derivesBounded_of_wireROM source compatible (fun _ _ h => WidthROM.mem_ofWireROM h) derived

/-- Any derivable message in a table-separated system automatically satisfies `Signed`. -/
theorem signed_of_derives {F : Type} [Field F] [DecidableEq F]
    (source : System F)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WireROM F} {root : Message F}
    (derived : Derives source rom root) :
    Signed source root := by
  intro target found
  obtain ⟨tree⟩ := derived
  cases tree with
  | table member =>
      rw [separated _ member] at found
      cases found
  | node original row lookup _ _ =>
      have hname := System.findChip_name lookup
      change source.findChip? original.name = some target at found
      rw [hname, lookup] at found
      cases Option.some.inj found
      exact receive_shape target row

/-- Any non-table derivable message names an actual chip of `source`. -/
theorem findChip_of_derives_of_not_mapClaim {F : Type} [Field F] [DecidableEq F]
    {source : System F} {rom : WireROM F} {root : Message F}
    (derived : Derives source rom root) (notMap : ¬ source.MapClaim root) :
    ∃ original, source.findChip? root.channel = some original := by
  obtain ⟨tree⟩ := derived
  cases tree with
  | table member => exact (notMap member).elim
  | node original row lookup _ _ =>
      refine ⟨original, ?_⟩
      change source.findChip? original.name = some original
      rwa [System.findChip_name lookup]

/-- Width-local `WidthROM.Valid` implies `WireROM.Valid` for `Erasure.rawROM`. -/
theorem rawROM_valid_of_widthROM_valid {F : Type} {wrom : WidthROM F} (valid : wrom.Valid) :
    (rawROM wrom).Valid :=
  rawROM_valid valid

end WireROMTransport

section FlatMessageProperties

private theorem checkNames_replicate_field (decls : Declarations) (n : Nat) :
    (Ty.tuple (List.replicate n .field)).checkNames decls = .ok () := by
  unfold Ty.checkNames
  induction n with
  | zero => simp [List.forIn_nil, bind, Except.bind, pure, Except.pure]
  | succ k ih =>
      rw [List.replicate_succ, List.forIn_cons]
      have hfield : Ty.field.checkNames decls = .ok () := by simp [Ty.checkNames]
      simpa only [hfield, bind, Except.bind, pure, Except.pure] using ih

private theorem mapM_layoutWith_replicate_field (resolve : String → Except DeclError Layout) (n : Nat) :
    (List.replicate n Ty.field).mapM (Ty.layoutWith resolve) =
      .ok (List.replicate n Layout.field) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.mapM_cons, List.replicate_succ]
      have hfield : Ty.field.layoutWith resolve = .ok .field := by simp [Ty.layoutWith]
      simp only [hfield, ih, bind, Except.bind, pure, Except.pure]

private theorem layout_replicate_field (decls : Declarations) (n : Nat) :
    decls.layout (.tuple (List.replicate n .field)) = .ok (.tuple (List.replicate n .field)) := by
  unfold Declarations.layout
  rw [checkNames_replicate_field]
  simp only [bind, Except.bind]
  unfold Declarations.expand Ty.layoutWith
  rw [mapM_layoutWith_replicate_field]
  rfl

private theorem decodeList_replicate_field {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (words : List F) :
    Layout.decodeList (List.replicate words.length .field) words =
      some (words.map Value.field) := by
  induction words with
  | nil => simp [Layout.decodeList]
  | cons w ws ih =>
      simp only [List.length_cons, List.replicate_succ, Layout.decodeList, Layout.width,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        Layout.decode, ih, bind, Option.bind, pure, List.map_cons]

private theorem tuple_fields_type {F : Type} (words : List F) :
    (Value.tuple (words.map Value.field) : Value F).type = .tuple (List.replicate words.length .field) := by
  simp only [Value.type, List.map_map]
  congr 1
  induction words with
  | nil => rfl
  | cons _ ws ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ, ih]
      simp [Value.type]

private theorem tuple_fields_wellFormed {F : Type} (decls : Declarations) (words : List F) :
    (Value.tuple (words.map Value.field) : Value F).wellFormed decls = true := by
  simp only [Value.wellFormed, List.map_map, List.all_map, List.all_eq_true]
  intro w _
  simp

/-- Packed flat field words always decode unconditionally over any declaration environment. -/
theorem pack_decode {F : Type} [NatCast F] [Zero F] [DecidableEq F]
    (decls : Declarations) (words : List F) :
    (pack words).decode decls = some (.tuple (words.map Value.field)) := by
  unfold WireValue.decode pack
  simp only [layout_replicate_field, Except.toOption, bind, Option.bind,
    Layout.decode, decodeList_replicate_field, pure,
    Value.hasType, tuple_fields_type, tuple_fields_wellFormed, decide_true, Bool.and_self, ↓reduceIte]

/-- Packed flat field words are unconditionally pointer-free over any declaration environment. -/
theorem pack_pointerFree {F : Type} (decls : Declarations) (words : List F) :
    (pack words).type.pointerFree decls = true := by
  unfold Ty.pointerFree pack
  rw [layout_replicate_field]
  simp only [Layout.pointerFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
  intro l hl
  have hEq := List.eq_of_mem_replicate hl
  subst hEq
  simp [Layout.pointerFree]

/-- Every flattened message is unconditionally well-formed over any declaration environment. -/
theorem flatten_wellFormed {F : Type} [Field F] [DecidableEq F]
    (decls : Declarations) (claim : Message F) :
    (flatten claim).WellFormed decls := by
  refine ⟨?_, ?_⟩
  · intro arg harg
    simp only [flatten, List.mem_singleton] at harg
    subst harg
    exact ⟨_, pack_decode decls _⟩
  · exact ⟨_, pack_decode decls _⟩

/-- Every flattened message unconditionally has pointer-free public arguments. -/
theorem flatten_publicArguments {F : Type} [Field F] [DecidableEq F]
    (decls : Declarations) (claim : Message F) :
    (flatten claim).PublicArguments decls := by
  intro arg harg
  simp only [flatten, List.mem_singleton] at harg
  subst harg
  exact pack_pointerFree decls _

/-- Whenever `claim` targets a dynamic chip of `source`, `Erasure.message source claim` is
unconditionally well-formed over any declaration environment. -/
theorem message_wellFormed_of_findChip {F : Type} [Field F] [DecidableEq F]
    (source : System F) (decls : Declarations) {claim : Message F} {original : Chip F}
    (found : source.findChip? claim.channel = some original) :
    (message source claim).WellFormed decls := by
  have hdyn : dynamic source claim.channel = true := by simp [dynamic, found]
  simp only [message, hdyn, ↓reduceIte]
  exact flatten_wellFormed decls claim

/-- Whenever `claim` targets a dynamic chip of `source`, `Erasure.message source claim`
unconditionally has pointer-free public arguments over any declaration environment. -/
theorem message_publicArguments_of_findChip {F : Type} [Field F] [DecidableEq F]
    (source : System F) (decls : Declarations) {claim : Message F} {original : Chip F}
    (found : source.findChip? claim.channel = some original) :
    (message source claim).PublicArguments decls := by
  have hdyn : dynamic source claim.channel = true := by simp [dynamic, found]
  simp only [message, hdyn, ↓reduceIte]
  exact flatten_publicArguments decls claim

end FlatMessageProperties

end Aiur.Circuit.Erasure

namespace Aiur.Optimized.Physical

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- Every prepared physical system is well-formed (unique chip names and in-bounds rows), directly
certified by its deduplication certificate. -/
theorem Prepared.system_wellFormed {artifact : Artifact F} (prepared : Prepared artifact) :
    prepared.system.WellFormed := by
  have checked := checkChips_iff.mp prepared.merged.certificate.2.2.2.2.2.2.2.1
  exact ⟨checked.1, checked.2.1⟩

/-- `Signed`-free forward transport from a typed `Erasure.typedROM` derivation on `artifact.system`
to a physical `Erasure.rawROM` derivation on `prepared.system`. -/
theorem Prepared.derives_forward {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : Derives artifact.system (Erasure.typedROM artifact.system rom) root) :
    Derives prepared.system (Erasure.rawROM rom) (Erasure.message artifact.system root) := by
  have erased := Erasure.derives_forward artifact.system prepared.compatible
    (table_separated artifact) derived
  have fixed := prepared.merged.certificate.entry_fixed
    (root := Erasure.message artifact.system root) (by simpa using entry)
  have merged := prepared.merged.certificate.derives_iff.mp erased
  simpa only [fixed, Prepared.system] using merged

/-- Forward transport from an arbitrary typed `WireROM` derivation on `artifact.system` to:
1. `Erasure.Signed artifact.system root`,
2. physical derivation on `prepared.system` over `Erasure.rawROM wrom`, and
3. grouped derivation on any certified `Grouping.Plan prepared.system id`. -/
theorem Prepared.derives_of_wireROM {artifact : Artifact F} (prepared : Prepared artifact)
    {wireRom : WireROM F} {wrom : WidthROM F}
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : Derives artifact.system wireRom root) :
    Erasure.Signed artifact.system root ∧
    Derives prepared.system (Erasure.rawROM wrom) (Erasure.message artifact.system root) ∧
    ∀ (id : String → Except String Nat) (plan : Grouping.Plan prepared.system id),
      plan.Derives (Erasure.rawROM wrom) (Erasure.message artifact.system root) := by
  have hSigned := Erasure.signed_of_derives artifact.system (table_separated artifact) derived
  have hTyped := Erasure.derives_of_wireROM artifact.system prepared.compatible sub derived
  have hPhys := prepared.derives_forward entry hTyped
  exact ⟨hSigned, hPhys, fun _ plan => plan.derives_complete hPhys⟩

/-- Heap-encoded specialization of `Prepared.derives_of_wireROM`. -/
theorem Prepared.derives_of_ofHeap {artifact : Artifact F} (prepared : Prepared artifact)
    (heap : Heap F) (encode : Nat → F)
    {root : Message F} (entry : root.channel ∈ artifact.entries)
    (derived : Derives artifact.system ((ROM.ofHeap heap encode).encode artifact.system.enums) root) :
    Erasure.Signed artifact.system root ∧
    Derives prepared.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode artifact.system.enums))
      (Erasure.message artifact.system root) ∧
    ∀ (id : String → Except String Nat) (plan : Grouping.Plan prepared.system id),
      plan.Derives
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode artifact.system.enums))
        (Erasure.message artifact.system root) :=
  prepared.derives_of_wireROM (fun _ _ h => WidthROM.mem_ofWireROM h) entry derived

/-- Exact characterization of `Prepared.checkMemo` acceptance. -/
theorem Prepared.checkMemo_iff {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} {root : Message F} {rows : List (WeightedRow F)} :
    prepared.checkMemo rom root rows = .ok () ↔
      root.channel ∈ artifact.entries ∧
      (∃ original, artifact.system.findChip? root.channel = some original ∧
        Erasure.messageShape root = Erasure.signature original) ∧
      prepared.system.checkMemo (Erasure.rawROM rom) (Erasure.message artifact.system root) rows = .ok () := by
  unfold Prepared.checkMemo
  by_cases selected : root.channel ∈ artifact.entries
  · simp only [List.contains_iff_mem, selected, ↓reduceIte, pure_bind, true_and]
    cases hfind : artifact.system.findChip? root.channel with
    | none =>
        simp [throw, throwThe, MonadExceptOf.throw]
    | some original =>
        simp only [Option.some.injEq, exists_eq_left']
        by_cases hshape : Erasure.messageShape root = Erasure.signature original
        · simp only [hshape, beq_self_eq_true, ↓reduceIte, true_and]
          cases hcheck : prepared.system.checkMemo (Erasure.rawROM rom)
              (Erasure.message artifact.system root) rows <;>
            simp [Except.mapError]
        · have hne : (Erasure.messageShape root == Erasure.signature original) = false :=
            beq_false_of_ne hshape
          simp [hne, hshape, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [selected, bind, Except.bind]

/-- Completeness of `Prepared.checkMemo` from a typed `Erasure.typedROM` derivation on
`artifact.system`. Because dynamic erased messages are flat tuples of `.field` wires, their
well-formedness and pointer-freedom hold unconditionally. -/
theorem Prepared.checkMemo_complete_of_derives {artifact : Artifact F} (prepared : Prepared artifact)
    {rom : WidthROM F} (valid : rom.Valid)
    {root : Message F} {original : Chip F}
    (entry : root.channel ∈ artifact.entries)
    (found : artifact.system.findChip? root.channel = some original)
    (derived : Derives artifact.system (Erasure.typedROM artifact.system rom) root) :
    ∃ rows, prepared.checkMemo rom root rows = .ok () := by
  have hSigned := Erasure.signed_of_derives artifact.system (table_separated artifact) derived
  have hShape := hSigned original found
  have hPhys := prepared.derives_forward entry derived
  have hCtx : prepared.system.checkContext (Erasure.rawROM rom)
      (Erasure.message artifact.system root) = .ok () :=
    System.checkContext_iff.mpr
      ⟨Erasure.message_wellFormed_of_findChip artifact.system prepared.system.enums found,
        Erasure.message_publicArguments_of_findChip artifact.system prepared.system.enums found,
        Erasure.rawROM_valid valid,
        prepared.system_wellFormed⟩
  obtain ⟨rows, hCheck⟩ := (prepared.system.checkMemo_derives_iff hCtx).mpr hPhys.memo
  exact ⟨rows, prepared.checkMemo_iff.mpr ⟨entry, ⟨original, found, hShape⟩, hCheck⟩⟩

/-- Completeness of `Prepared.checkMemo` directly from a typed `WireROM` derivation on
`artifact.system` and any valid `WidthROM` containing its raw word payloads. -/
theorem Prepared.checkMemo_of_wireROM {artifact : Artifact F} (prepared : Prepared artifact)
    {wireRom : WireROM F} {wrom : WidthROM F} (valid : wrom.Valid)
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {root : Message F} {original : Chip F}
    (entry : root.channel ∈ artifact.entries)
    (found : artifact.system.findChip? root.channel = some original)
    (derived : Derives artifact.system wireRom root) :
    ∃ rows, prepared.checkMemo wrom root rows = .ok () :=
  prepared.checkMemo_complete_of_derives valid entry found
    (Erasure.derives_of_wireROM artifact.system prepared.compatible sub derived)

/-- Variant of `Prepared.checkMemo_of_wireROM` deriving chip presence from `¬ artifact.system.MapClaim root`. -/
theorem Prepared.checkMemo_of_wireROM_of_not_mapClaim {artifact : Artifact F} (prepared : Prepared artifact)
    {wireRom : WireROM F} {wrom : WidthROM F} (valid : wrom.Valid)
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {root : Message F}
    (entry : root.channel ∈ artifact.entries)
    (notMap : ¬ artifact.system.MapClaim root)
    (derived : Derives artifact.system wireRom root) :
    ∃ rows, prepared.checkMemo wrom root rows = .ok () := by
  obtain ⟨original, found⟩ := Erasure.findChip_of_derives_of_not_mapClaim derived notMap
  exact prepared.checkMemo_of_wireROM valid sub entry found derived

/-- Variant of `Prepared.checkMemo_of_wireROM` deriving chip presence from `ArtifactValid`. -/
theorem Prepared.checkMemo_of_wireROM_of_valid {program : Program F} {entries : List String}
    {artifact : Artifact F} (hvalid : ArtifactValid program entries artifact)
    (prepared : Prepared artifact)
    {wireRom : WireROM F} {wrom : WidthROM F} (valid : wrom.Valid)
    (sub : ∀ a w, (a, w) ∈ wireRom.entries → (a, w.words) ∈ wrom.entries)
    {root : Message F} (entry : root.channel ∈ entries)
    (derived : Derives artifact.system wireRom root) :
    ∃ rows, prepared.checkMemo wrom root rows = .ok () := by
  obtain ⟨original, found⟩ := Option.isSome_iff_exists.mp (hvalid.entry_chip entry)
  exact prepared.checkMemo_of_wireROM valid sub
    (by simpa only [hvalid.entries_eq] using entry) found derived

/-- Completeness of `Prepared.checkMemo` for the canonical heap-encoded `WidthROM`. -/
theorem Prepared.checkMemo_of_ofHeap {artifact : Artifact F} (prepared : Prepared artifact)
    (heap : Heap F) (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {root : Message F} {original : Chip F}
    (entry : root.channel ∈ artifact.entries)
    (found : artifact.system.findChip? root.channel = some original)
    (derived : Derives artifact.system ((ROM.ofHeap heap encode).encode artifact.system.enums) root) :
    ∃ rows, prepared.checkMemo (WidthROM.ofHeapEncode heap encode artifact.system.enums) root rows = .ok () :=
  prepared.checkMemo_of_wireROM
    (WidthROM.ofHeapEncode_valid heap encode artifact.system.enums distinct)
    (fun _ _ h => WidthROM.mem_ofWireROM h)
    entry found derived

/-- End-to-end `Prepared.checkMemo` completeness for the canonical heap-encoded `WidthROM` over any
`ArtifactValid` artifact, needing neither `Erasure.Signed` nor explicit `findChip?` witnesses. -/
theorem Prepared.checkMemo_of_ofHeap_of_valid {program : Program F} {entries : List String}
    {artifact : Artifact F} (hvalid : ArtifactValid program entries artifact)
    (prepared : Prepared artifact)
    (heap : Heap F) (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {root : Message F} (entry : root.channel ∈ entries)
    (derived : Derives artifact.system ((ROM.ofHeap heap encode).encode artifact.system.enums) root) :
    ∃ rows, prepared.checkMemo (WidthROM.ofHeapEncode heap encode artifact.system.enums) root rows = .ok () :=
  prepared.checkMemo_of_wireROM_of_valid hvalid
    (WidthROM.ofHeapEncode_valid heap encode artifact.system.enums distinct)
    (fun _ _ h => WidthROM.mem_ofWireROM h)
    entry derived

end Aiur.Optimized.Physical

section AxiomAudit

/-- info: 'Aiur.WidthROM.ofWireROM_valid_of_addr_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.WidthROM.ofWireROM_valid_of_addr_functional

/-- info: 'Aiur.WidthROM.ofHeapEncode_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.WidthROM.ofHeapEncode_valid

/-- info: 'Aiur.WidthROM.decode_toWireROM_mem_of_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.WidthROM.decode_toWireROM_mem_of_encode

/-- info: 'Aiur.WidthROM.decode_typedROM_mem_of_ofHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.WidthROM.decode_typedROM_mem_of_ofHeap

/-- info: 'Aiur.Circuit.Erasure.derives_of_wireROM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Circuit.Erasure.derives_of_wireROM

/-- info: 'Aiur.Circuit.Erasure.derivesBounded_of_wireROM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Circuit.Erasure.derivesBounded_of_wireROM

/-- info: 'Aiur.Circuit.Erasure.derives_of_ofHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Circuit.Erasure.derives_of_ofHeap

/-- info: 'Aiur.Circuit.Erasure.signed_of_derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Circuit.Erasure.signed_of_derives

/-- info: 'Aiur.Circuit.Erasure.rawROM_valid_of_widthROM_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Circuit.Erasure.rawROM_valid_of_widthROM_valid

/-- info: 'Aiur.Optimized.Physical.Prepared.system_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.system_wellFormed

/-- info: 'Aiur.Optimized.Physical.Prepared.derives_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.derives_forward

/-- info: 'Aiur.Optimized.Physical.Prepared.derives_of_wireROM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.derives_of_wireROM

/-- info: 'Aiur.Optimized.Physical.Prepared.derives_of_ofHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.derives_of_ofHeap

/-- info: 'Aiur.Optimized.Physical.Prepared.checkMemo_complete_of_derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.checkMemo_complete_of_derives

/-- info: 'Aiur.Optimized.Physical.Prepared.checkMemo_of_wireROM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.checkMemo_of_wireROM

/-- info: 'Aiur.Optimized.Physical.Prepared.checkMemo_of_ofHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.checkMemo_of_ofHeap

/-- info: 'Aiur.Optimized.Physical.Prepared.checkMemo_of_ofHeap_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.Physical.Prepared.checkMemo_of_ofHeap_of_valid

end AxiomAudit

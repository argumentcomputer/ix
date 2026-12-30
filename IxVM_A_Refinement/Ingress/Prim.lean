import IxVM_A_Refinement.Ingress.Blake3World
import Aiur.Library.Blake3.BlockLoop

/-! # Bytes and words at source level

The checked byte and word operations of IxVM's library (`UInt8`, `UInt32`, `UInt64`, `Fields`)
as the observed source semantics evaluates them, against Lean's `UInt8`, `UInt32` and
`UInt64`. Each lemma takes an observed derivation (`ObsFn`, inverted by the generated path
lemmas) and concludes what it returns and that it leaves the heap as it found it.

No lemma assumes a hint honest. A hinted word (`u32.add`, `u32.add3`) is pinned by the
byte-range lookup of its bytes (`UInt8::range_pair`) and the carry relation the source
constrains on it; a byte comes from a static table whose rows the lookup returns.

* Representation: a byte is `bv b` (its value as a field element, as `RepU8`); a word is
  `wv w`, its four little-endian bytes (`w4`, as `RepU32`).
* Maps: the rows of `UInt8::raw_xor`, `raw_xor_split4`, `raw_xor_split7`, `from_field`, and
  the inversion of `range_pair` and `from_field`.
* Words: `UInt32::{compact, from_fields, add, add3, xor, rotr8, rotr16, xor_rotr7,
  xor_rotr12}` compute `+`, `^^^` and `Blake3.Pure.rotateRight` (through the byte-level
  identities of `Aiur.Library.Blake3`'s model: `xor_spec`, `rotr8_spec`, …).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

namespace IxVM.Refinement.Ingress

open IxVM_A (F)
open IxVM.Refinement.Blake3Obs

/-! ## Bytes and words -/

/-- **A checked byte** (`UInt8::U8`) as IxVM holds it: its value as a field element. -/
abbrev bv (b : UInt8) : SourceValue F := .field (b.toNat : F)

/-- **A word from its four little-endian bytes** (`UInt32::U32 = [U8; 4]`). -/
def w4 (b0 b1 b2 b3 : UInt8) : SourceValue F := .tuple [bv b0, bv b1, bv b2, bv b3]

/-- **A word** as IxVM holds it: its four little-endian bytes. -/
def wv (w : UInt32) : SourceValue F :=
  w4 (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1] (Blake3.Pure.wordBytes w)[2]
    (Blake3.Pure.wordBytes w)[3]

theorem wv_wordOfBytes (b0 b1 b2 b3 : UInt8) :
    wv (Aiur.Library.Blake3.wordOfBytes b0 b1 b2 b3) = w4 b0 b1 b2 b3 := by
  rw [wv, Aiur.Library.Blake3.wordBytes_wordOfBytes]
  rfl

/-- Every word is the word of its bytes. -/
theorem wv_bytes (w : UInt32) :
    Aiur.Library.Blake3.wordOfBytes (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1]
      (Blake3.Pure.wordBytes w)[2] (Blake3.Pure.wordBytes w)[3] = w :=
  Aiur.Library.Blake3.wordOfBytes_wordBytes w

theorem toNat_ofNat_lt {x : Nat} (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  first
  | (rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hx)
  | (simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx])
  | (simp [UInt8.toNat_ofNat]; omega)
  | simp; omega

theorem bv_ofNat {x : Nat} (hx : x < 256) : bv (UInt8.ofNat x) = .field (x : F) := by
  simp only [bv, toNat_ofNat_lt hx]

theorem byte_lt (b : UInt8) : b.toNat < 256 := by
  have := b.toNat_lt
  omega

theorem natCast_byte_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : (a : F) = (b : F)) :
    a = b :=
  IxVM_A.natCast_inj (by omega) (by omega) h

theorem bv_inj {a b : UInt8} (h : bv a = bv b) : a = b :=
  UInt8.ext (natCast_byte_inj (byte_lt a) (byte_lt b) (Value.field.inj h))

/-! ## Evaluation steps -/

theorem ok_inj {x y : SourceValue F}
    (h : (Except.ok x : Except EvalError (SourceValue F)) = .ok y) : x = y :=
  Except.ok.inj h

theorem binop_add {x y : F} {r : SourceValue F}
    (h : evalBinOp .add (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x + y) :=
  (Except.ok.inj h).symm

theorem binop_sub {x y : F} {r : SourceValue F}
    (h : evalBinOp .sub (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x - y) :=
  (Except.ok.inj h).symm

theorem binop_mul {x y : F} {r : SourceValue F}
    (h : evalBinOp .mul (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x * y) :=
  (Except.ok.inj h).symm

theorem binop_div {x y : F} {r : SourceValue F} (hy : y ≠ 0)
    (h : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x / y) := by
  have e : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok (.field (x / y)) := by
    first
    | simp [evalBinOp, hy]
    | (unfold evalBinOp; simp [hy])
    | (show (if y = 0 then _ else _) = _; rw [if_neg hy])
  rw [e] at h
  exact (Except.ok.inj h).symm

theorem base_ne_zero : (4294967296 : F) ≠ 0 := by decide

theorem proj_w4_0 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3) 0 = .ok (bv b0) := rfl
theorem proj_w4_1 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3) 1 = .ok (bv b1) := rfl
theorem proj_w4_2 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3) 2 = .ok (bv b2) := rfl
theorem proj_w4_3 (b0 b1 b2 b3 : UInt8) : projectValue (w4 b0 b1 b2 b3) 3 = .ok (bv b3) := rfl

/-- A projection of a tuple, read off. -/
theorem proj_getElem (items : List (SourceValue F)) (i : Nat) (hi : i < items.length) :
    projectValue (.tuple items) i = .ok items[i] := by
  simp [projectValue, List.getElem?_eq_getElem hi]

theorem proj_inv {items : List (SourceValue F)} {i : Nat} {v : SourceValue F} (hi : i < items.length)
    (h : projectValue (.tuple items) i = .ok v) : v = items[i] :=
  (ok_inj ((proj_getElem items i hi).symm.trans h)).symm

/-! ## The byte tables -/

theorem mem_zip_map {α β γ : Type} {l : List α} {f : α → β} {g : α → γ} {x : α} (hx : x ∈ l) :
    (f x, g x) ∈ (l.map f).zip (l.map g) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (ih hx)

theorem mem_zip_map_iff {α β γ : Type} {l : List α} {f : α → β} {g : α → γ} {p : β × γ} :
    p ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, p = (f x, g x) := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, .inl rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨x, hx, rfl⟩

theorem pair_mem {a b : Nat} (ha : a < 256) (hb : b < 256) : (a, b) ∈ IxVM_A.pairInputs :=
  List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩

/-- The static map `UInt8::from_field`. -/
def fromFieldMap : Aiur.MapDecl := IxVM_A.coreTables.maps[0]'(by decide)
/-- The static map `UInt8::range_pair`. -/
def rangePairMap : Aiur.MapDecl := IxVM_A.coreTables.maps[2]'(by decide)
/-- The static map `UInt8::raw_xor`. -/
def rawXorMap : Aiur.MapDecl := IxVM_A.coreTables.maps[3]'(by decide)
/-- The static map `UInt8::raw_xor_split4`. -/
def rawXorSplit4Map : Aiur.MapDecl := IxVM_A.coreTables.maps[7]'(by decide)
/-- The static map `UInt8::raw_xor_split7`. -/
def rawXorSplit7Map : Aiur.MapDecl := IxVM_A.coreTables.maps[8]'(by decide)

theorem fromField_none : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? "UInt8::from_field" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A_Refinement.Blake3World.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A_Refinement.Blake3World.maps) (n := 0) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

theorem rangePair_none : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? "UInt8::range_pair" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A_Refinement.Blake3World.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A_Refinement.Blake3World.maps) (n := 2) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

theorem rawXor_none : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? "UInt8::raw_xor" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A_Refinement.Blake3World.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A_Refinement.Blake3World.maps) (n := 3) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

theorem rawXorSplit4_none : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? "UInt8::raw_xor_split4" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A_Refinement.Blake3World.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A_Refinement.Blake3World.maps) (n := 7) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

theorem rawXorSplit7_none : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? "UInt8::raw_xor_split7" = none :=
  Program.sourceFunction?_of_key
    (IxVM_A_Refinement.Blake3World.mapKeys_fresh _ (List.getElem_mem (l := IxVM_A_Refinement.Blake3World.maps) (n := 8) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

theorem rawXor_row {a b : Nat} (ha : a < 256) (hb : b < 256) :
    lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor" ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.field ((Nat.xor a b : Nat) : F)) := by
  have member : rawXorMap ∈ IxVM_A.coreTables.maps := List.getElem_mem _
  have rows : IxVM_A.coreTables.mapRows rawXorMap =
      IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorsTable.rows := by
    simp only [Aiur.Program.mapRows, show rawXorMap.input = "UInt8::pair_inputs" from rfl,
      show rawXorMap.output = "UInt8::pair_xors" from rfl, IxVM_A.find_pairInputsT,
      IxVM_A.find_pairXors]
  have row : (⟨[.field (a : F), .field (b : F)], .field ((Nat.xor a b : Nat) : F)⟩ : MapEntry F) ∈
      IxVM_A.coreTables.mapEntries rawXorMap := by
    apply Aiur.mapEntry_mem_iff.mpr
    rw [rows]
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorsTable, List.map_map]
    convert mem_zip_map (pair_mem ha hb) using 1
    simp [IxVM_A.coreRow, IxVM_A.coreLeaf]
  have looked := Aiur.lookupMap_of_entry (A := Nat) IxVM_A.tablesChecked member row
  simpa [Constant.toValue, Value.mapAddress, show rawXorMap.name = "UInt8::raw_xor" from rfl,
    IxVM_A_Refinement.Blake3World.source] using looked

theorem rawXorSplit4_row {a b : Nat} (ha : a < 256) (hb : b < 256) :
    lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split4"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.tuple [.field ((Nat.xor a b / 16 : Nat) : F),
        .field (((Nat.xor a b % 16) * 16 : Nat) : F)]) := by
  have member : rawXorSplit4Map ∈ IxVM_A.coreTables.maps := List.getElem_mem _
  have rows : IxVM_A.coreTables.mapRows rawXorSplit4Map =
      IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorParts4Table.rows := by
    simp only [Aiur.Program.mapRows, show rawXorSplit4Map.input = "UInt8::pair_inputs" from rfl,
      show rawXorSplit4Map.output = "UInt8::pair_xor_parts4" from rfl, IxVM_A.find_pairInputsT,
      IxVM_A.find_pairXorParts4]
  have row : (⟨[.field (a : F), .field (b : F)], .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
      .field (((Nat.xor a b % 16) * 16 : Nat) : F)]⟩ : MapEntry F) ∈
      IxVM_A.coreTables.mapEntries rawXorSplit4Map := by
    apply Aiur.mapEntry_mem_iff.mpr
    rw [rows]
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorParts4Table, List.map_map]
    convert mem_zip_map (pair_mem ha hb) using 1
    simp [IxVM_A.coreRow, IxVM_A.coreLeaf]
  have looked := Aiur.lookupMap_of_entry (A := Nat) IxVM_A.tablesChecked member row
  simpa [Constant.toValue, Value.mapAddress,
    show rawXorSplit4Map.name = "UInt8::raw_xor_split4" from rfl, IxVM_A_Refinement.Blake3World.source] using looked

theorem rawXorSplit7_row {a b : Nat} (ha : a < 256) (hb : b < 256) :
    lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split7"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.tuple [.field ((Nat.xor a b / 128 : Nat) : F),
        .field (((Nat.xor a b % 128) * 2 : Nat) : F)]) := by
  have member : rawXorSplit7Map ∈ IxVM_A.coreTables.maps := List.getElem_mem _
  have rows : IxVM_A.coreTables.mapRows rawXorSplit7Map =
      IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorParts7Table.rows := by
    simp only [Aiur.Program.mapRows, show rawXorSplit7Map.input = "UInt8::pair_inputs" from rfl,
      show rawXorSplit7Map.output = "UInt8::pair_xor_parts7" from rfl, IxVM_A.find_pairInputsT,
      IxVM_A.find_pairXorParts7]
  have row : (⟨[.field (a : F), .field (b : F)], .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
      .field (((Nat.xor a b % 128) * 2 : Nat) : F)]⟩ : MapEntry F) ∈
      IxVM_A.coreTables.mapEntries rawXorSplit7Map := by
    apply Aiur.mapEntry_mem_iff.mpr
    rw [rows]
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorParts7Table, List.map_map]
    convert mem_zip_map (pair_mem ha hb) using 1
    simp [IxVM_A.coreRow, IxVM_A.coreLeaf]
  have looked := Aiur.lookupMap_of_entry (A := Nat) IxVM_A.tablesChecked member row
  simpa [Constant.toValue, Value.mapAddress,
    show rawXorSplit7Map.name = "UInt8::raw_xor_split7" from rfl, IxVM_A_Refinement.Blake3World.source] using looked

theorem find_fromFieldMap :
    IxVM_A.coreTables.findMap? "UInt8::from_field" = some fromFieldMap := by
  decide +kernel

theorem find_rangePairMap :
    IxVM_A.coreTables.findMap? "UInt8::range_pair" = some rangePairMap := by
  decide +kernel

theorem find_rawXorMap :
    IxVM_A.coreTables.findMap? "UInt8::raw_xor" = some rawXorMap := by
  decide +kernel

theorem find_rawXorSplit4Map :
    IxVM_A.coreTables.findMap? "UInt8::raw_xor_split4" = some rawXorSplit4Map := by
  decide +kernel

theorem find_rawXorSplit7Map :
    IxVM_A.coreTables.findMap? "UInt8::raw_xor_split7" = some rawXorSplit7Map := by
  decide +kernel

/-- **Any successful `UInt8::from_field` lookup** returns its input, and the input is a byte. -/
theorem fromField_mapCall_inv {v w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A_Refinement.Blake3World.source.tables "UInt8::from_field" [v] h = some (w, h')) :
    w = v ∧ h' = h ∧ ∃ x : Nat, x < 256 ∧ v = .field (x : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::from_field" [v] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::from_field" = some map at found
    rw [find_fromFieldMap, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows fromFieldMap =
        IxVM_A.byteInputsTable.rows.zip IxVM_A.byteValuesTable.rows := by
      simp only [Aiur.Program.mapRows, show fromFieldMap.input = "UInt8::byte_inputs" from rfl,
        show fromFieldMap.output = "UInt8::byte_values" from rfl, IxVM_A.find_byteInputs,
        IxVM_A.find_byteValues]
    change (key, row) ∈ IxVM_A.coreTables.mapRows fromFieldMap at mem
    rw [rows] at mem
    simp only [IxVM_A.byteInputsTable, IxVM_A.byteValuesTable, List.map_map] at mem
    obtain ⟨x, hx, hkr⟩ := mem_zip_map_iff.mp mem
    simp only [List.mem_range] at hx
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp [Constant.toValue, Value.mapAddress] at hv
    subst hv
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, x, hx, rfl⟩

/-- **Any successful `UInt8::range_pair` lookup** returns `()` and witnesses that both inputs are
bytes. -/
theorem rangePair_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A_Refinement.Blake3World.source.tables "UInt8::range_pair" [v1, v2] h = some (w, h')) :
    w = .tuple [] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::range_pair" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::range_pair" = some map at found
    rw [find_rangePairMap, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rangePairMap =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairUnitsTable.rows := by
      simp only [Aiur.Program.mapRows, show rangePairMap.input = "UInt8::pair_inputs" from rfl,
        show rangePairMap.output = "UInt8::pair_units" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairUnits]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rangePairMap at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairUnitsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, a, b, ha, hb, rfl, rfl⟩

/-- **Any successful `UInt8::raw_xor` lookup** witnesses that both inputs are bytes and returns
their XOR. -/
theorem rawXor_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .field ((Nat.xor a b : Nat) : F) := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::raw_xor" = some map at found
    rw [find_rawXorMap, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rawXorMap =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorsTable.rows := by
      simp only [Aiur.Program.mapRows, show rawXorMap.input = "UInt8::pair_inputs" from rfl,
        show rawXorMap.output = "UInt8::pair_xors" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairXors]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rawXorMap at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, ha, hb, rfl, rfl, by simp [Constant.toValue, Value.mapAddress]⟩

/-- **Any successful `UInt8::raw_xor_split4` lookup** witnesses that both inputs are bytes and
returns the XOR split into its high nibble and shifted low nibble. -/
theorem rawXorSplit4_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split4" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                  .field (((Nat.xor a b % 16) * 16 : Nat) : F)] := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split4" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::raw_xor_split4" = some map at found
    rw [find_rawXorSplit4Map, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rawXorSplit4Map =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorParts4Table.rows := by
      simp only [Aiur.Program.mapRows, show rawXorSplit4Map.input = "UInt8::pair_inputs" from rfl,
        show rawXorSplit4Map.output = "UInt8::pair_xor_parts4" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairXorParts4]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rawXorSplit4Map at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorParts4Table, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, ha, hb, rfl, rfl, by simp [Constant.toValue, Value.mapAddress]⟩

/-- **Any successful `UInt8::raw_xor_split7` lookup** witnesses that both inputs are bytes and
returns the XOR split into its top bit and shifted low seven bits. -/
theorem rawXorSplit7_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split7" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                  .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::raw_xor_split7" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM_A.coreTables.findMap? "UInt8::raw_xor_split7" = some map at found
    rw [find_rawXorSplit7Map, Option.some.injEq] at found
    subst found
    have rows : IxVM_A.coreTables.mapRows rawXorSplit7Map =
        IxVM_A.pairInputsTTable.rows.zip IxVM_A.pairXorParts7Table.rows := by
      simp only [Aiur.Program.mapRows, show rawXorSplit7Map.input = "UInt8::pair_inputs" from rfl,
        show rawXorSplit7Map.output = "UInt8::pair_xor_parts7" from rfl, IxVM_A.find_pairInputsT,
        IxVM_A.find_pairXorParts7]
    change (key, row) ∈ IxVM_A.coreTables.mapRows rawXorSplit7Map at mem
    rw [rows] at mem
    simp only [IxVM_A.pairInputsTTable, IxVM_A.pairXorParts7Table, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM_A.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM_A.coreRow, IxVM_A.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨rfl, a, b, ha, hb, rfl, rfl, by simp [Constant.toValue, Value.mapAddress]⟩

theorem fromField_row {x : Nat} (hx : x < 256) :
    lookupMap IxVM_A_Refinement.Blake3World.source.tables "UInt8::from_field" ([.field (x : F)] : List (SourceValue F)) =
      .ok (.field (x : F)) := by
  have member : fromFieldMap ∈ IxVM_A.coreTables.maps := List.getElem_mem _
  have rows : IxVM_A.coreTables.mapRows fromFieldMap =
      IxVM_A.byteInputsTable.rows.zip IxVM_A.byteValuesTable.rows := by
    simp only [Aiur.Program.mapRows, show fromFieldMap.input = "UInt8::byte_inputs" from rfl,
      show fromFieldMap.output = "UInt8::byte_values" from rfl, IxVM_A.find_byteInputs,
      IxVM_A.find_byteValues]
  have row : (⟨[.field (x : F)], .field (x : F)⟩ : MapEntry F) ∈
      IxVM_A.coreTables.mapEntries fromFieldMap := by
    apply Aiur.mapEntry_mem_iff.mpr
    rw [rows]
    simp only [IxVM_A.byteInputsTable, IxVM_A.byteValuesTable, List.map_map]
    convert mem_zip_map (List.mem_range.mpr hx) using 1
    simp [IxVM_A.coreRow, IxVM_A.coreLeaf]
  have looked := Aiur.lookupMap_of_entry (A := Nat) IxVM_A.tablesChecked member row
  simpa [Constant.toValue, Value.mapAddress, show fromFieldMap.name = "UInt8::from_field" from rfl,
    IxVM_A_Refinement.Blake3World.source] using looked

/-! ## Map calls in an observed derivation -/

/-- An observed call of a map is the map's row for its arguments. -/
theorem obs_map {name : String} (hfn : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? name = none)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn W name args h r h' cs) : mapCall IxVM_A_Refinement.Blake3World.source.tables name args h = some (r, h') :=
  EvalFn.map_row hfn ev.erase

theorem obs_map_row {name : String} (hfn : IxVM_A_Refinement.Blake3World.source.program.sourceFunction? name = none)
    {args : List (SourceValue F)} {row : Constant F}
    (hrow : lookupMap IxVM_A_Refinement.Blake3World.source.tables name args = .ok row)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn W name args h r h' cs) : r = row.toValue ∧ h' = h := by
  have hm := obs_map hfn ev
  simp only [mapCall, hrow, Option.some.injEq, Prod.mk.injEq] at hm
  exact ⟨hm.1.symm, hm.2.symm⟩

/-! ## `UInt8` -/

theorem u8_toField {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨he, hh, -⟩ := «UInt8::to_field».obs ev
  exact ⟨he, hh⟩

/-- **`UInt8::from_field` checks a byte**: it returns its input, which is a byte. -/
theorem u8_fromField {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::from_field" [x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧ r = bv b ∧ h' = h := by
  obtain ⟨rfl, rfl, n, hn, rfl⟩ := fromField_mapCall_inv (obs_map fromField_none ev)
  exact ⟨UInt8.ofNat n, (bv_ofNat hn).symm, (bv_ofNat hn).symm, rfl⟩

/-- **`UInt8::from_fields` checks two bytes**: its result is its inputs, which are bytes. -/
theorem u8_fromFields {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::from_fields" [x, y] h r h' cs) :
    ∃ a b : UInt8, x = bv a ∧ y = bv b ∧ r = .tuple [bv a, bv b] ∧ h' = h := by
  obtain ⟨v1, m2, cs12, ev14, rfl, rfl, -⟩ := «UInt8::from_fields».obs ev
  obtain ⟨-, rfl, a, b, ha, hb, rfl, rfl⟩ := rangePair_mapCall_inv (obs_map rangePair_none ev14)
  exact ⟨UInt8.ofNat a, UInt8.ofNat b, (bv_ofNat ha).symm, (bv_ofNat hb).symm,
    by rw [bv_ofNat ha, bv_ofNat hb], rfl⟩

theorem u8_xor {a b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor" [bv a, bv b] h r h' cs) : r = bv (a ^^^ b) ∧ h' = h := by
  obtain ⟨cs4, ev6, -⟩ := «UInt8::xor».obs ev
  obtain ⟨rfl, rfl⟩ := obs_map_row rawXor_none (rawXor_row (byte_lt a) (byte_lt b)) ev6
  refine ⟨?_, rfl⟩
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [Constant.toValue, Value.mapAddress, bv, hx]

/-- The two parts of `UInt8::xor_split4`: the xor's high nibble, and its low nibble times 16. -/
theorem u8_xorSplit4 {a b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split4" [bv a, bv b] h r h' cs) :
    r = .tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
      .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)] ∧ h' = h := by
  obtain ⟨cs4, ev6, -⟩ := «UInt8::xor_split4».obs ev
  obtain ⟨rfl, rfl⟩ := obs_map_row rawXorSplit4_none (rawXorSplit4_row (byte_lt a) (byte_lt b)) ev6
  refine ⟨?_, rfl⟩
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [Constant.toValue, Value.mapAddress, hx]

/-- The two parts of `UInt8::xor_split7`: the xor's top bit, and its low seven bits times 2. -/
theorem u8_xorSplit7 {a b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split7" [bv a, bv b] h r h' cs) :
    r = .tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
      .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)] ∧ h' = h := by
  obtain ⟨cs4, ev6, -⟩ := «UInt8::xor_split7».obs ev
  obtain ⟨rfl, rfl⟩ := obs_map_row rawXorSplit7_none (rawXorSplit7_row (byte_lt a) (byte_lt b)) ev6
  refine ⟨?_, rfl⟩
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [Constant.toValue, Value.mapAddress, hx]

/-- `UInt8::join4` / `join7`: the first part of `high` plus the second of `low`. -/
theorem u8_join4 {r : SourceValue F} {x0 x1 y0 y1 : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::join4" [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]]
      h r h' cs) : r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨u1, u2, pr11, rfl, pr15, op8, -⟩ := «UInt8::join4».obs ev
  obtain rfl := proj_inv (by simp) pr11
  obtain rfl := proj_inv (by simp) pr15
  exact ⟨binop_add op8, rfl⟩

theorem u8_join7 {r : SourceValue F} {x0 x1 y0 y1 : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::join7" [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]]
      h r h' cs) : r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨u1, u2, pr11, rfl, pr15, op8, -⟩ := «UInt8::join7».obs ev
  obtain rfl := proj_inv (by simp) pr11
  obtain rfl := proj_inv (by simp) pr15
  exact ⟨binop_add op8, rfl⟩

/-! ## Direct inversion helpers for `ObsExpr` -/

theorem obs_find_head {k : String} {v : SourceValue F} {rest : Environment F Nat} :
    ((k, v) :: rest).find? (·.1 == k) = some (k, v) := by
  simp [List.find?_cons]

theorem obs_find_tail {k k' : String} {v v' : SourceValue F} {rest : Environment F Nat}
    (hne : (k' == k) = false) (h : rest.find? (·.1 == k) = some (k, v)) :
    ((k', v') :: rest).find? (·.1 == k) = some (k, v) := by
  simp [List.find?_cons, hne, h]

local macro "find_loc" : tactic =>
  `(tactic| repeat (first | exact obs_find_head | apply obs_find_tail (by decide)))

theorem obsVar_inv {types : Types} {locals : Environment F Nat} {name : String}
    {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.var name) h r h' cs) :
    r = v ∧ h' = h ∧ cs = [] := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨(Prod.mk.inj (Option.some.inj (l.symm.trans hlook))).2, rfl, rfl⟩

theorem obsIdx_inv {types : Types} {locals : Environment F Nat}
    {name : String} {v r : SourceValue F} {i : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.index (.var name) i) h r h' cs) :
    projectValue v i = .ok r ∧ h' = h := by
  obtain ⟨inp, dv, hpr⟩ := d.index_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hlook dv
  exact ⟨hpr, rfl⟩

theorem obsLetBind_inv {types : Types} {locals : Environment F Nat}
    {name : String} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.bind name) e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types ((name, v) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_bind_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

theorem obsLetWild_inv {types : Types} {locals : Environment F Nat}
    {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue .wildcard e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types locals body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_wildcard_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

theorem obsLetTuple2_inv {types : Types} {locals : Environment F Nat}
    {x0 x1 : String} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.tuple [.bind x0, .bind x1]) e body) h r h' cs) :
    ∃ v0 v1 hm c1 c2, ObsExpr W types locals e h (.tuple [v0, v1]) hm c1 ∧
      ObsExpr W types ((x0, v0) :: (x1, v1) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  cases v with
  | tuple vs =>
    rw [matchPattern_tuple] at hmt
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at hmt
    subst hmt
    exact ⟨v0, v1, hm, c1, c2, de, db⟩
  | field _ | ptr _ _ | construct _ _ _ =>
    simp [World.matchPattern, matchPatternWith] at hmt

theorem obsCall0_inv {locals : Environment F Nat} {name : String}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) []) h r h' cs) :
    ∃ cf, ObsFn W name [] h r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨rfl, rfl, rfl⟩ := args.nil_inv
  exact ⟨cf, evf⟩

theorem obsCall1_inv {locals : Environment F Nat} {name : String}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0]) h r h' cs) :
    ∃ v0 hm c0 cf, ObsExpr W [] locals e0 h v0 hm c0 ∧ ObsFn W name [v0] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a0, -⟩ := args.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a0.nil_inv
  exact ⟨v0, hm, c0, cf, d0, evf⟩

theorem obsCall2_inv {locals : Environment F Nat} {name : String}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1]) h r h' cs) :
    ∃ v0 v1 h1 hm c0 c1 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 hm c1 ∧
      ObsFn W name [v0, v1] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  exact ⟨v0, v1, h1, hm, c0, c1, cf, d0, d1, evf⟩

theorem obsCall3_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2]) h r h' cs) :
    ∃ v0 v1 v2 h1 h2 hm c0 c1 c2 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 hm c2 ∧
      ObsFn W name [v0, v1, v2] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, vs2, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
  exact ⟨v0, v1, v2, h1, h2, hm, c0, c1, c2, cf, d0, d1, d2, evf⟩

theorem obsCall4_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3]) h r h' cs) :
    ∃ v0 v1 v2 v3 h1 h2 h3 hm c0 c1 c2 c3 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 hm c3 ∧
      ObsFn W name [v0, v1, v2, v3] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, vs2, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, vs3, h4, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  exact ⟨v0, v1, v2, v3, h1, h2, h3, hm, c0, c1, c2, c3, cf, d0, d1, d2, d3, evf⟩

theorem obsCall5_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3, e4]) h r h' cs) :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4 hm c0 c1 c2 c3 c4 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 h4 c3 ∧
      ObsExpr W [] locals e4 h4 v4 hm c4 ∧
      ObsFn W name [v0, v1, v2, v3, v4] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, vs2, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, vs3, h4, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨v4, vs4, h5, c4, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a5.nil_inv
  exact ⟨v0, v1, v2, v3, v4, h1, h2, h3, h4, hm, c0, c1, c2, c3, c4, cf, d0, d1, d2, d3, d4, evf⟩

theorem obsAssertEq_inv {types : Types} {locals : Environment F Nat}
    {a : Assertion} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W types locals (.builtin (.assertEq a) [e0, e1]) h r h' cs) :
    ∃ v h1 c0 c1, ObsExpr W types locals e0 h v h1 c0 ∧ ObsExpr W types locals e1 h1 v h' c1 := by
  obtain ⟨vs, args, hap⟩ := d.builtin_inv
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨rfl, -⟩ := Builtin.assertEq_inv hap
  exact ⟨v0, h1, c0, c1, d0, d1⟩

theorem obsArray4_vars_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {v0 v1 v2 v3 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, v0))
    (h1 : locals.find? (·.1 == n1) = some (n1, v1))
    (h2 : locals.find? (·.1 == n2) = some (n2, v2))
    (h3 : locals.find? (·.1 == n3) = some (n3, v3))
    (d : ObsExpr W [] locals (.array [.var n0, .var n1, .var n2, .var n3]) h r h' cs) :
    r = .tuple [v0, v1, v2, v3] ∧ h' = h := by
  obtain ⟨vs, args, rfl⟩ := d.array_inv
  obtain ⟨u0, us0, m0, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨u1, us1, m1, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨u2, us2, m2, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨u3, us3, m3, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h2 d2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h3 d3
  exact ⟨rfl, rfl⟩

/-- **`UInt8::xor_check_right`** checks that its right field operand is a byte and returns
`(a ^^^ b, b)`. -/
theorem u8_xorCheckRight {a : UInt8} {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_check_right" [bv a, x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧ r = .tuple [bv (a ^^^ b), bv b] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt8.xor_check_right.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt8.xor_check_right, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", bv a), ("b", x)]
    (.tuple [.call "UInt8::raw_xor" (some []) [.var "a", .var "b"], .var "b"]) h r h' cs at d0
  obtain ⟨vs, dargs, rfl⟩ := d0.tuple_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, d1, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, d2, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨u1, u2, n1, n2, _, _, _, da1, da2, evm⟩ := obsCall2_inv d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) d2
  obtain ⟨rfl, a', b', ha', hb', haeq, rfl, rfl⟩ := rawXor_mapCall_inv (obs_map rawXor_none evm)
  have ha_eq : a.toNat = a' := natCast_byte_inj (byte_lt a) ha' (Value.field.inj haeq)
  subst ha_eq
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

/-- **`UInt8::xor_split4_check_right`** checks that its right field operand is a byte and returns
`(xor_split4(a, b), b)`. -/
theorem u8_xorSplit4CheckRight {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split4_check_right" [bv a, x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)], bv b] ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt8.xor_split4_check_right.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt8.xor_split4_check_right, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", bv a), ("b", x)]
    (.tuple [.call "UInt8::raw_xor_split4" (some []) [.var "a", .var "b"], .var "b"])
    h r h' cs at d0
  obtain ⟨vs, dargs, rfl⟩ := d0.tuple_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, d1, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, d2, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨u1, u2, n1, n2, _, _, _, da1, da2, evm⟩ := obsCall2_inv d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) d2
  obtain ⟨rfl, a', b', ha', hb', haeq, rfl, rfl⟩ :=
    rawXorSplit4_mapCall_inv (obs_map rawXorSplit4_none evm)
  have ha_eq : a.toNat = a' := natCast_byte_inj (byte_lt a) ha' (Value.field.inj haeq)
  subst ha_eq
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

/-- **`UInt8::xor_split7_check_right`** checks that its right field operand is a byte and returns
`(xor_split7(a, b), b)`. -/
theorem u8_xorSplit7CheckRight {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split7_check_right" [bv a, x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)], bv b] ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt8.xor_split7_check_right.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt8.xor_split7_check_right, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", bv a), ("b", x)]
    (.tuple [.call "UInt8::raw_xor_split7" (some []) [.var "a", .var "b"], .var "b"])
    h r h' cs at d0
  obtain ⟨vs, dargs, rfl⟩ := d0.tuple_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, d1, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, d2, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨u1, u2, n1, n2, _, _, _, da1, da2, evm⟩ := obsCall2_inv d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) d2
  obtain ⟨rfl, a', b', ha', hb', haeq, rfl, rfl⟩ :=
    rawXorSplit7_mapCall_inv (obs_map rawXorSplit7_none evm)
  have ha_eq : a.toNat = a' := natCast_byte_inj (byte_lt a) ha' (Value.field.inj haeq)
  subst ha_eq
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

/-! ## `UInt32` -/

open Aiur.Library.Blake3 (wordOfBytes wordOfBytes_toNat)

theorem u32_fromBytes {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_bytes" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨he, hh, -⟩ := «UInt32::from_bytes».obs ev
  exact ⟨he, hh⟩

theorem u32_toBytes {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::to_bytes" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨he, hh, -⟩ := «UInt32::to_bytes».obs ev
  exact ⟨he, hh⟩

/-- **`UInt32::from_fields` checks four bytes** (whatever its input): it returns a word. -/
theorem u32_fromFields {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_fields" [x] h r h' cs) :
    ∃ c0 c1 c2 c3 : UInt8, r = w4 c0 c1 c2 c3 ∧ h' = h := by
  obtain ⟨m2, cs12, v15, v16, x_b0, x_b1, m51, cs61, v64, v65, x_b2, x_b3, pr25, pr35, ev14, pr74,
    pr84, ev63, rfl, rfl, -⟩ := «UInt32::from_fields».obs ev
  obtain ⟨c0, c1, -, -, e1, rfl⟩ := u8_fromFields ev14
  obtain ⟨c2, c3, -, -, e2, rfl⟩ := u8_fromFields ev63
  obtain ⟨rfl, rfl⟩ : x_b0 = bv c0 ∧ x_b1 = bv c1 := by simpa using e1
  obtain ⟨rfl, rfl⟩ : x_b2 = bv c2 ∧ x_b3 = bv c3 := by simpa using e2
  exact ⟨c0, c1, c2, c3, rfl, rfl⟩

/-- **`UInt32::compact`**: the word's value as a field element. -/
theorem u32_compact {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::compact" [w4 b0 b1 b2 b3] h r h' cs) :
    r = .field ((wordOfBytes b0 b1 b2 b3).toNat : F) ∧ h' = h := by
  obtain ⟨x1, y2, m3, x9, y10, m11, x17, y18, m19, cs28, v31, y43, cs53, v56, y68, cs78, v81, y93,
    cs103, v106, pr40, ev30, pr65, ev55, op49, op24, pr90, ev80, op74, op16, pr115, ev105, op99,
    op8, -⟩ := «UInt32::compact».obs ev
  obtain rfl := ok_inj ((proj_w4_0 b0 b1 b2 b3).symm.trans pr40)
  obtain rfl := ok_inj ((proj_w4_1 b0 b1 b2 b3).symm.trans pr65)
  obtain rfl := ok_inj ((proj_w4_2 b0 b1 b2 b3).symm.trans pr90)
  obtain rfl := ok_inj ((proj_w4_3 b0 b1 b2 b3).symm.trans pr115)
  obtain ⟨rfl, rfl⟩ := u8_toField ev30
  obtain ⟨rfl, rfl⟩ := u8_toField ev55
  obtain ⟨rfl, rfl⟩ := u8_toField ev80
  obtain ⟨rfl, rfl⟩ := u8_toField ev105
  obtain rfl := binop_mul op49
  obtain rfl := binop_add op24
  obtain rfl := binop_mul op74
  obtain rfl := binop_add op16
  obtain rfl := binop_mul op99
  obtain rfl := binop_add op8
  refine ⟨?_, rfl⟩
  rw [wordOfBytes_toNat]
  congr 1
  simp only [Aiur.Library.U32.pack]
  push_cast
  ring

theorem u32_compact_wv {a : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::compact" [wv a] h r h' cs) : r = .field (a.toNat : F) ∧ h' = h := by
  have := u32_compact (b0 := (Blake3.Pure.wordBytes a)[0]) (b1 := (Blake3.Pure.wordBytes a)[1])
    (b2 := (Blake3.Pure.wordBytes a)[2]) (b3 := (Blake3.Pure.wordBytes a)[3]) ev
  rwa [wv_bytes] at this

/-- **`UInt32::from_field` unpacks a field element below `2^32` into its four little-endian bytes.** -/
theorem u32_fromField {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_field" [.field x] h r h' cs) :
    ∃ c0 c1 c2 c3 : UInt8, r = w4 c0 c1 c2 c3 ∧ h' = h ∧
      ZMod.val x = (wordOfBytes c0 c1 c2 c3).toNat ∧ ZMod.val x < 4294967296 := by
  obtain ⟨k10, v14, m15, cs25, v47, m50, cs58, -, ev27, ev60, heq76, rfl, rfl, -⟩ :=
    «UInt32::from_field».obs ev
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := u32_fromFields ev27
  obtain ⟨rfl, rfl⟩ := u32_compact ev60
  have hlt : (wordOfBytes c0 c1 c2 c3).toNat < 4294967296 := (wordOfBytes c0 c1 c2 c3).toNat_lt
  have hx : ((wordOfBytes c0 c1 c2 c3).toNat : F) = x := Value.field.inj heq76
  have hval : ZMod.val x = (wordOfBytes c0 c1 c2 c3).toNat := by
    rw [← hx]
    exact ZMod.val_natCast_of_lt (lt_trans hlt (by decide))
  exact ⟨c0, c1, c2, c3, rfl, rfl, hval, hval ▸ hlt⟩

theorem word_lt (w : UInt32) : w.toNat < Aiur.Library.U32.base := by
  have := w.toNat_lt
  simp only [Aiur.Library.U32.base]
  omega

/-- A word's bytes give back a word of the value they pack to. -/
theorem w4_eq_wv {c0 c1 c2 c3 : UInt8} {w : UInt32}
    (hw : (wordOfBytes c0 c1 c2 c3).toNat = w.toNat) : w4 c0 c1 c2 c3 = (wv w : SourceValue F) := by
  have e : wordOfBytes c0 c1 c2 c3 = w := UInt32.ext hw
  rw [← e, wv_wordOfBytes]

/-- **`UInt32::add`** computes wrapping addition, whatever word the hint supplies. -/
theorem u32_add {a b : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add" [wv a, wv b] h r h' cs) : r = wv (a + b) ∧ h' = h := by
  obtain ⟨k10, v25, v26, v27, v28, m30, cs38, v41, m53, cs61, v64, m76, cs84, v87, m99, cs107,
    v110, v129, v130, v131, v132, m134, cs142, v145, m157, cs165, v168, m180, cs188, v191, m203,
    cs211, v214, v225, m226, cs236, v247, x255, m257, x263, y264, m265, x271, y272, m273, cs282,
    cs296, cs310, v332, y341, pr50, ev40, pr73, ev63, pr96, ev86, pr119, ev109, pr154, ev144,
    pr177, ev167, pr200, ev190, pr223, ev213, ty12, ev238, ev284, ev298, op278, ev312, op270,
    op262, op356, op347, heq364, rfl, rfl, -⟩ := «UInt32::add».obs ev
  obtain ⟨-, rfl⟩ := u8_toField ev40
  obtain ⟨-, rfl⟩ := u8_toField ev63
  obtain ⟨-, rfl⟩ := u8_toField ev86
  obtain ⟨-, rfl⟩ := u8_toField ev109
  obtain ⟨-, rfl⟩ := u8_toField ev144
  obtain ⟨-, rfl⟩ := u8_toField ev167
  obtain ⟨-, rfl⟩ := u8_toField ev190
  obtain ⟨-, rfl⟩ := u8_toField ev213
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := u32_fromFields ev238
  obtain ⟨rfl, rfl⟩ := u32_compact_wv ev284
  obtain ⟨rfl, rfl⟩ := u32_compact_wv ev298
  obtain ⟨rfl, rfl⟩ := u32_compact ev312
  obtain rfl := binop_add op278
  obtain rfl := binop_sub op270
  obtain rfl := binop_div base_ne_zero op262
  obtain rfl := binop_sub op356
  obtain rfl := binop_mul op347
  refine ⟨?_, rfl⟩
  have hc := Value.field.inj heq364
  have key := (Aiur.Library.U32.add_words_check_iff Aiur.Library.U32.Goldilocks.compatible
    (word_lt a) (word_lt b) (word_lt (wordOfBytes c0 c1 c2 c3))).1
    (by first | exact hc | simpa [Aiur.Library.U32.base] using hc)
  apply w4_eq_wv
  rw [key, UInt32.toNat_add]
  first | rfl | simp [Aiur.Library.U32.base] | (simp [Aiur.Library.U32.base, UInt32.size])

/-- **`UInt32::add3`** computes wrapping addition of three words. -/
theorem u32_add3 {a b c : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add3" [wv a, wv b, wv c] h r h' cs) :
    r = wv (a + b + c) ∧ h' = h := by
  obtain ⟨k10, v26, v27, v28, v29, m31, cs39, v42, m54, cs62, v65, m77, cs85, v88, m100, cs108,
    v111, v130, v131, v132, v133, m135, cs143, v146, m158, cs166, v169, m181, cs189, v192, m204,
    cs212, v215, v234, v235, v236, v237, m239, cs247, v250, m262, cs270, v273, m285, cs293, v296,
    m308, cs316, v319, v330, m331, cs341, v352, x360, m362, x368, y369, m370, x376, y377, m378,
    x384, y385, m386, cs395, cs409, cs423, cs437, v459, x467, y468, y476, pr51, ev41, pr74, ev64,
    pr97, ev87, pr120, ev110, pr155, ev145, pr178, ev168, pr201, ev191, pr224, ev214, pr259, ev249,
    pr282, ev272, pr305, ev295, pr328, ev318, ty12, ev343, ev397, ev411, op391, ev425, op383,
    ev439, op375, op367, op491, op482, op500, op474, heq508, rfl, rfl, -⟩ := «UInt32::add3».obs ev
  obtain ⟨-, rfl⟩ := u8_toField ev41
  obtain ⟨-, rfl⟩ := u8_toField ev64
  obtain ⟨-, rfl⟩ := u8_toField ev87
  obtain ⟨-, rfl⟩ := u8_toField ev110
  obtain ⟨-, rfl⟩ := u8_toField ev145
  obtain ⟨-, rfl⟩ := u8_toField ev168
  obtain ⟨-, rfl⟩ := u8_toField ev191
  obtain ⟨-, rfl⟩ := u8_toField ev214
  obtain ⟨-, rfl⟩ := u8_toField ev249
  obtain ⟨-, rfl⟩ := u8_toField ev272
  obtain ⟨-, rfl⟩ := u8_toField ev295
  obtain ⟨-, rfl⟩ := u8_toField ev318
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := u32_fromFields ev343
  obtain ⟨rfl, rfl⟩ := u32_compact_wv ev397
  obtain ⟨rfl, rfl⟩ := u32_compact_wv ev411
  obtain rfl := binop_add op391
  obtain ⟨rfl, rfl⟩ := u32_compact_wv ev425
  obtain rfl := binop_add op383
  obtain ⟨rfl, rfl⟩ := u32_compact ev439
  obtain rfl := binop_sub op375
  obtain rfl := binop_div base_ne_zero op367
  obtain rfl := binop_sub op491
  obtain rfl := binop_mul op482
  obtain rfl := binop_sub op500
  obtain rfl := binop_mul op474
  refine ⟨?_, rfl⟩
  have hc := Value.field.inj heq508
  have key := (Aiur.Library.U32.add3_words_check_iff Aiur.Library.U32.Goldilocks.compatible
    (word_lt a) (word_lt b) (word_lt c) (word_lt (wordOfBytes c0 c1 c2 c3))).1
    (by first | exact hc | simpa [Aiur.Library.U32.base] using hc)
  apply w4_eq_wv
  rw [key, UInt32.toNat_add, UInt32.toNat_add]
  first
  | (simp only [Aiur.Library.U32.base]; omega)
  | (norm_num [Aiur.Library.U32.base]; omega)
  | (simp [Aiur.Library.U32.base, Nat.add_mod])
  | (rw [Nat.add_mod (_ % _), Nat.mod_mod, ← Nat.add_mod]; rfl)

theorem u32_xor_w4 {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::xor" [w4 a0 a1 a2 a3, w4 b0 b1 b2 b3] h r h' cs) :
    r = w4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) ∧ h' = h := by
  obtain ⟨v3, v4, v5, v6, m9, cs17, v20, v21, m43, cs51, v54, v55, m77, cs85, v88, v89, m111,
    cs119, v122, v123, rfl, pr30, pr40, ev19, pr64, pr74, ev53, pr98, pr108, ev87, pr132, pr142,
    ev121, rfl, -⟩ := «UInt32::xor».obs ev
  obtain rfl := ok_inj ((proj_w4_0 a0 a1 a2 a3).symm.trans pr30)
  obtain rfl := ok_inj ((proj_w4_0 b0 b1 b2 b3).symm.trans pr40)
  obtain rfl := ok_inj ((proj_w4_1 a0 a1 a2 a3).symm.trans pr64)
  obtain rfl := ok_inj ((proj_w4_1 b0 b1 b2 b3).symm.trans pr74)
  obtain rfl := ok_inj ((proj_w4_2 a0 a1 a2 a3).symm.trans pr98)
  obtain rfl := ok_inj ((proj_w4_2 b0 b1 b2 b3).symm.trans pr108)
  obtain rfl := ok_inj ((proj_w4_3 a0 a1 a2 a3).symm.trans pr132)
  obtain rfl := ok_inj ((proj_w4_3 b0 b1 b2 b3).symm.trans pr142)
  obtain ⟨rfl, rfl⟩ := u8_xor ev19
  obtain ⟨rfl, rfl⟩ := u8_xor ev53
  obtain ⟨rfl, rfl⟩ := u8_xor ev87
  obtain ⟨rfl, rfl⟩ := u8_xor ev121
  exact ⟨rfl, rfl⟩

theorem u32_xor {a b : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::xor" [wv a, wv b] h r h' cs) : r = wv (a ^^^ b) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := u32_xor_w4 ev
  refine ⟨?_, rfl⟩
  rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.xor_spec, wv_bytes, wv_bytes]

theorem u32_rotr8 {a : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::rotr8" [wv a] h r h' cs) :
    r = wv (Blake3.Pure.rotateRight a 8) ∧ h' = h := by
  obtain ⟨v3, v4, v5, v6, rfl, pr16, pr26, pr36, pr46, rfl, -⟩ := «UInt32::rotr8».obs ev
  rw [wv] at pr16 pr26 pr36 pr46
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr16)
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr26)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr36)
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr46)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr8_spec, wv_wordOfBytes]
  try rfl

theorem u32_rotr16 {a : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::rotr16" [wv a] h r h' cs) :
    r = wv (Blake3.Pure.rotateRight a 16) ∧ h' = h := by
  obtain ⟨v3, v4, v5, v6, rfl, pr16, pr26, pr36, pr46, rfl, -⟩ := «UInt32::rotr16».obs ev
  rw [wv] at pr16 pr26 pr36 pr46
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr16)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr26)
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr36)
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr46)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr16_spec, wv_wordOfBytes]
  try rfl

theorem u32_xor_rotr12 {a b : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::xor_rotr12" [wv a, wv b] h r h' cs) :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 12) ∧ h' = h := by
  obtain ⟨v1, m2, cs12, v15, v16, v37, m38, cs48, v51, v52, v73, m74, cs84, v87, v88, v109, m110,
    cs120, v123, v124, v147, v148, v149, v150, m153, cs161, m181, cs189, m209, cs217, m237, cs245,
    pr25, pr35, ev14, pr61, pr71, ev50, pr97, pr107, ev86, pr133, pr143, ev122, rfl, ev163, ev191,
    ev219, ev247, rfl, -⟩ := «UInt32::xor_rotr12».obs ev
  rw [wv] at pr25 pr35 pr61 pr71 pr97 pr107 pr133 pr143
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr25)
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr35)
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr61)
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr71)
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr97)
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr107)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr133)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr143)
  obtain ⟨rfl, rfl⟩ := u8_xorSplit4 ev14
  obtain ⟨rfl, rfl⟩ := u8_xorSplit4 ev50
  obtain ⟨rfl, rfl⟩ := u8_xorSplit4 ev86
  obtain ⟨rfl, rfl⟩ := u8_xorSplit4 ev122
  obtain ⟨rfl, rfl⟩ := u8_join4 ev163
  obtain ⟨rfl, rfl⟩ := u8_join4 ev191
  obtain ⟨rfl, rfl⟩ := u8_join4 ev219
  obtain ⟨rfl, rfl⟩ := u8_join4 ev247
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (Aiur.Library.U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
    first | (push_cast; ring) | push_cast | simp

theorem u32_xor_rotr7 {a b : UInt32} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::xor_rotr7" [wv a, wv b] h r h' cs) :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 7) ∧ h' = h := by
  obtain ⟨v1, m2, cs12, v15, v16, v37, m38, cs48, v51, v52, v73, m74, cs84, v87, v88, v109, m110,
    cs120, v123, v124, v147, v148, v149, v150, m153, cs161, m181, cs189, m209, cs217, m237, cs245,
    pr25, pr35, ev14, pr61, pr71, ev50, pr97, pr107, ev86, pr133, pr143, ev122, rfl, ev163, ev191,
    ev219, ev247, rfl, -⟩ := «UInt32::xor_rotr7».obs ev
  rw [wv] at pr25 pr35 pr61 pr71 pr97 pr107 pr133 pr143
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr25)
  obtain rfl := ok_inj ((proj_w4_0 _ _ _ _).symm.trans pr35)
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr61)
  obtain rfl := ok_inj ((proj_w4_1 _ _ _ _).symm.trans pr71)
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr97)
  obtain rfl := ok_inj ((proj_w4_2 _ _ _ _).symm.trans pr107)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr133)
  obtain rfl := ok_inj ((proj_w4_3 _ _ _ _).symm.trans pr143)
  obtain ⟨rfl, rfl⟩ := u8_xorSplit7 ev14
  obtain ⟨rfl, rfl⟩ := u8_xorSplit7 ev50
  obtain ⟨rfl, rfl⟩ := u8_xorSplit7 ev86
  obtain ⟨rfl, rfl⟩ := u8_xorSplit7 ev122
  obtain ⟨rfl, rfl⟩ := u8_join7 ev163
  obtain ⟨rfl, rfl⟩ := u8_join7 ev191
  obtain ⟨rfl, rfl⟩ := u8_join7 ev219
  obtain ⟨rfl, rfl⟩ := u8_join7 ev247
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (Aiur.Library.U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
    first | (push_cast; ring) | push_cast | simp

/-! ## Fused `UInt32` add/XOR-rotate primitives -/

private def u32WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array
    [.call "UInt8::to_field" (some []) [.index (.var v) 0],
     .call "UInt8::to_field" (some []) [.index (.var v) 1],
     .call "UInt8::to_field" (some []) [.index (.var v) 2],
     .call "UInt8::to_field" (some []) [.index (.var v) 3]]

private theorem obsWordFields_heap {locals : Environment F Nat} {v : String} {w : UInt32}
    (hv : locals.find? (·.1 == v) = some (v, wv w))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (u32WordFieldsExpr v) h r h' cs) : h' = h := by
  obtain ⟨vs, dargs, -⟩ := d.array_inv
  obtain ⟨v0, vs0, h1, _, _, rfl, d0, a1, -⟩ := dargs.cons_inv
  obtain ⟨v1, vs1, h2, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, vs2, h3, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, vs3, h4, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  have step : ∀ {i : Nat} {ha hb : Heap F} {u : SourceValue F} {c : List (Call F)},
      ObsExpr W [] locals (.call "UInt8::to_field" (some []) [.index (.var v) i]) ha u hb c →
      hb = ha := by
    intro i ha hb u c dc
    obtain ⟨u0, hm, _, _, di, evc⟩ := obsCall1_inv dc
    obtain ⟨-, rfl⟩ := obsIdx_inv hv di
    exact (u8_toField evc).2
  rw [step d3, step d2, step d1, step d0]

private theorem proj_wv {w : UInt32} {i : Nat} (hi : i < 4) :
    projectValue (wv w : SourceValue F) i = .ok (bv (Blake3.Pure.wordBytes w)[i]) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

private theorem obsXorCheckStep_inv {locals : Environment F Nat}
    {d : UInt32} {rawV : SourceValue F} {i : Nat} (hi : i < 4)
    {xi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hd : locals.find? (·.1 == "d") = some ("d", wv d))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind xi, .bind ri])
        (.call "UInt8::xor_check_right" (some []) [.index (.var "d") i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (b : UInt8) (c' : List (Call F)),
      ObsExpr W [] ((xi, bv ((Blake3.Pure.wordBytes d)[i] ^^^ b)) :: (ri, bv b) :: locals)
        body h r h' c' := by
  obtain ⟨vx, vr, hm, _, c2, dc, db⟩ := obsLetTuple2_inv ev
  obtain ⟨u0, u1, h1, h2, _, _, _, du0, du1, evc⟩ := obsCall2_inv dc
  obtain ⟨pr0, rfl⟩ := obsIdx_inv hd du0
  obtain rfl := ok_inj ((proj_wv (w := d) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_inv hraw du1
  obtain ⟨b, -, hr, rfl⟩ := u8_xorCheckRight evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, c2, db⟩

private def u32Add3XorRotrBody (o0 o1 o2 o3 : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4)
      (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b", u32WordFieldsExpr "c"]) "u32.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                        (.call "UInt32::compact" (some []) [.var "b"]))
          (.call "UInt32::compact" (some []) [.var "c"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add3 carry", runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))))
         (.binary .sub (.var "carry") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result", .array [.var o0, .var o1, .var o2, .var o3]]

private theorem obsExpr_u32Add3XorRotr_inv {a b c d : UInt32} {o0 o1 o2 o3 : String}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (d0 : ObsExpr W [] [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)]
      (u32Add3XorRotrBody o0 o1 o2 o3) h r h' cs) :
    ∃ (r0 r1 r2 r3 : UInt8) (v2 rawV : SourceValue F) (carF : F) (cr : List (Call F)),
      wordOfBytes r0 r1 r2 r3 = a + b + c ∧
      r = .tuple [wv (a + b + c), v2] ∧
      ObsExpr W []
        (("carry", .field carF) :: ("result", w4 r0 r1 r2 r3) ::
         ("x3", bv ((Blake3.Pure.wordBytes d)[3] ^^^ r3)) :: ("r3", bv r3) ::
         ("x2", bv ((Blake3.Pure.wordBytes d)[2] ^^^ r2)) :: ("r2", bv r2) ::
         ("x1", bv ((Blake3.Pure.wordBytes d)[1] ^^^ r1)) :: ("r1", bv r1) ::
         ("x0", bv ((Blake3.Pure.wordBytes d)[0] ^^^ r0)) :: ("r0", bv r0) ::
         ("raw", rawV) :: [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)])
        (.array [.var o0, .var o1, .var o2, .var o3]) h v2 h' cr := by
  unfold u32Add3XorRotrBody at d0
  obtain ⟨rawV, h1, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, h1a, _, _, rfl, dwfa, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, h1b, _, _, rfl, dwfb, dt2, -⟩ := dt1.cons_inv
  obtain ⟨_, _, h1c, _, _, rfl, dwfc, dt3, -⟩ := dt2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt3.nil_inv
  have h1a_eq := obsWordFields_heap (by find_loc) dwfa
  have h1b_eq := obsWordFields_heap (by find_loc) dwfb
  have h1c_eq := obsWordFields_heap (by find_loc) dwfc
  subst h1a_eq h1b_eq h1c_eq
  obtain ⟨r0, _, d2⟩ := obsXorCheckStep_inv (i := 0) (by decide) (by find_loc) (by find_loc) d1
  obtain ⟨r1, _, d3⟩ := obsXorCheckStep_inv (i := 1) (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorCheckStep_inv (i := 2) (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorCheckStep_inv (i := 3) (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨resV, hres, _, _, dres, d6⟩ := obsLetBind_inv d5
  obtain ⟨rfl, rfl⟩ := obsArray4_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) dres
  obtain ⟨carV, hcar, _, _, dcar, d7⟩ := obsLetBind_inv d6
  obtain ⟨xdiv, ydiv, hdiv, _, _, dsub, d429, opdiv, -⟩ := dcar.binary_inv
  obtain ⟨xsub, ysub, hsub, _, _, dadd2, dcr, opsub, -⟩ := dsub.binary_inv
  obtain ⟨xadd2, yadd2, hadd2, _, _, dadd1, dcc, opadd2, -⟩ := dadd2.binary_inv
  obtain ⟨xadd1, yadd1, hadd1, _, _, dca, dcb, opadd1, -⟩ := dadd1.binary_inv
  obtain ⟨va, ha1, _, _, dva, eva⟩ := obsCall1_inv dca
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dva
  obtain ⟨rfl, rfl⟩ := u32_compact_wv eva
  obtain ⟨vb, hb1, _, _, dvb, evb⟩ := obsCall1_inv dcb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvb
  obtain ⟨rfl, rfl⟩ := u32_compact_wv evb
  obtain rfl := binop_add opadd1
  obtain ⟨vc, hc1, _, _, dvc, evc⟩ := obsCall1_inv dcc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvc
  obtain ⟨rfl, rfl⟩ := u32_compact_wv evc
  obtain rfl := binop_add opadd2
  obtain ⟨vr, hr1, _, _, dvr, evr⟩ := obsCall1_inv dcr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (v := w4 r0 r1 r2 r3) (by find_loc) dvr
  obtain ⟨rfl, rfl⟩ := u32_compact evr
  obtain rfl := binop_sub opsub
  obtain ⟨rfl, rfl, rfl⟩ := d429.literal_inv
  obtain rfl := binop_div base_ne_zero opdiv
  obtain ⟨_, hass, _, _, dass, d8⟩ := obsLetWild_inv d7
  obtain ⟨veq, heq1, _, _, dlhs, drhs⟩ := obsAssertEq_inv dass
  obtain ⟨rfl, rfl, rfl⟩ := drhs.literal_inv
  obtain ⟨xm2, ym2, hm2, _, _, dmul1, dsub2, opmul2, -⟩ := dlhs.binary_inv
  obtain ⟨xm1, ym1, hm1, _, _, dcv1, dsub1, opmul1, -⟩ := dmul1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcv1
  obtain ⟨xs1, ys1, hs1, _, _, dcv2, dlit1, opsub1, -⟩ := dsub1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcv2
  obtain ⟨rfl, rfl, rfl⟩ := dlit1.literal_inv
  obtain rfl := binop_sub opsub1
  obtain rfl := binop_mul opmul1
  obtain ⟨xs2, ys2, hs2, _, _, dcv3, dlit2, opsub2, -⟩ := dsub2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcv3
  obtain ⟨rfl, rfl, rfl⟩ := dlit2.literal_inv
  obtain rfl := binop_sub opsub2
  have hzero := binop_mul opmul2
  have hc := (Value.field.inj hzero).symm
  have key := (Aiur.Library.U32.add3_words_check_iff Aiur.Library.U32.Goldilocks.compatible
    (word_lt a) (word_lt b) (word_lt c) (word_lt (wordOfBytes r0 r1 r2 r3))).1
    (by first | exact hc | simpa [Aiur.Library.U32.base] using hc)
  have hw : wordOfBytes r0 r1 r2 r3 = a + b + c := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add, UInt32.toNat_add]
    first
    | (simp only [Aiur.Library.U32.base]; omega)
    | (norm_num [Aiur.Library.U32.base]; omega)
    | (simp [Aiur.Library.U32.base, Nat.add_mod])
    | (rw [Nat.add_mod (_ % _), Nat.mod_mod, ← Nat.add_mod]; rfl)
  obtain ⟨vs, dargs, rfl⟩ := d8.tuple_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, darr, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (v := w4 r0 r1 r2 r3) (by find_loc) dvres
  have hw4 : w4 r0 r1 r2 r3 = (wv (a + b + c) : SourceValue F) := by
    rw [← hw, wv_wordOfBytes]
  exact ⟨r0, r1, r2, r3, v2, rawV, _, _, hw, congrArg (fun x => Value.tuple [x, v2]) hw4, darr⟩

/-- **`UInt32::add3_xor_rotr16`** computes `(a + b + c, rotateRight (d ^^^ (a + b + c)) 16)`. -/
theorem u32_add3_xor_rotr16 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add3_xor_rotr16" [wv a, wv b, wv c, wv d] h r h' cs) :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16)] ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt32.add3_xor_rotr16.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt32.add3_xor_rotr16, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)]
    (u32Add3XorRotrBody "x2" "x3" "x0" "x1") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, v2, _, _, _, hw, rfl, darr⟩ := obsExpr_u32Add3XorRotr_inv d0
  obtain ⟨rfl, rfl⟩ := obsArray4_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) darr
  have hrot : w4 ((Blake3.Pure.wordBytes d)[2] ^^^ r2) ((Blake3.Pure.wordBytes d)[3] ^^^ r3)
      ((Blake3.Pure.wordBytes d)[0] ^^^ r0) ((Blake3.Pure.wordBytes d)[1] ^^^ r1) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr16_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hw]
  exact ⟨congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot, rfl⟩

/-- **`UInt32::add3_xor_rotr8`** computes `(a + b + c, rotateRight (d ^^^ (a + b + c)) 8)`. -/
theorem u32_add3_xor_rotr8 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add3_xor_rotr8" [wv a, wv b, wv c, wv d] h r h' cs) :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8)] ∧
      h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt32.add3_xor_rotr8.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt32.add3_xor_rotr8, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)]
    (u32Add3XorRotrBody "x1" "x2" "x3" "x0") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, v2, _, _, _, hw, rfl, darr⟩ := obsExpr_u32Add3XorRotr_inv d0
  obtain ⟨rfl, rfl⟩ := obsArray4_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) darr
  have hrot : w4 ((Blake3.Pure.wordBytes d)[1] ^^^ r1) ((Blake3.Pure.wordBytes d)[2] ^^^ r2)
      ((Blake3.Pure.wordBytes d)[3] ^^^ r3) ((Blake3.Pure.wordBytes d)[0] ^^^ r0) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr8_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hw]
  exact ⟨congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot, rfl⟩

private theorem obsXorSplit4CheckStep_inv {locals : Environment F Nat}
    {b : UInt32} {rawV : SourceValue F} {i : Nat} (hi : i < 4)
    {pi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hb : locals.find? (·.1 == "b") = some ("b", wv b))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (x : UInt8) (c' : List (Call F)),
      ObsExpr W []
        ((pi, .tuple [.field ((((Blake3.Pure.wordBytes b)[i] ^^^ x).toNat / 16 : Nat) : F),
                      .field (((((Blake3.Pure.wordBytes b)[i] ^^^ x).toNat % 16) * 16 : Nat) : F)]) ::
         (ri, bv x) :: locals) body h r h' c' := by
  obtain ⟨vp, vr, hm, _, c2, dc, db⟩ := obsLetTuple2_inv ev
  obtain ⟨u0, u1, h1, h2, _, _, _, du0, du1, evc⟩ := obsCall2_inv dc
  obtain ⟨pr0, rfl⟩ := obsIdx_inv hb du0
  obtain rfl := ok_inj ((proj_wv (w := b) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_inv hraw du1
  obtain ⟨x, -, hr, rfl⟩ := u8_xorSplit4CheckRight evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨x, c2, db⟩

private theorem obsXorSplit7CheckStep_inv {locals : Environment F Nat}
    {b : UInt32} {rawV : SourceValue F} {i : Nat} (hi : i < 4)
    {pi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hb : locals.find? (·.1 == "b") = some ("b", wv b))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (x : UInt8) (c' : List (Call F)),
      ObsExpr W []
        ((pi, .tuple [.field ((((Blake3.Pure.wordBytes b)[i] ^^^ x).toNat / 128 : Nat) : F),
                      .field (((((Blake3.Pure.wordBytes b)[i] ^^^ x).toNat % 128) * 2 : Nat) : F)]) ::
         (ri, bv x) :: locals) body h r h' c' := by
  obtain ⟨vp, vr, hm, _, c2, dc, db⟩ := obsLetTuple2_inv ev
  obtain ⟨u0, u1, h1, h2, _, _, _, du0, du1, evc⟩ := obsCall2_inv dc
  obtain ⟨pr0, rfl⟩ := obsIdx_inv hb du0
  obtain rfl := ok_inj ((proj_wv (w := b) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_inv hraw du1
  obtain ⟨x, -, hr, rfl⟩ := u8_xorSplit7CheckRight evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨x, c2, db⟩

private def u32Add2TailExpr (rotExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "c"])
                      (.call "UInt32::compact" (some []) [.var "d"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result", rotExpr]

private theorem obsAdd2Tail_inv {locals : Environment F Nat}
    {c d : UInt32} {r0 r1 r2 r3 : UInt8} {rotExpr : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hc_loc : locals.find? (·.1 == "c") = some ("c", wv c))
    (hd_loc : locals.find? (·.1 == "d") = some ("d", wv d))
    (hr0 : locals.find? (·.1 == "r0") = some ("r0", bv r0))
    (hr1 : locals.find? (·.1 == "r1") = some ("r1", bv r1))
    (hr2 : locals.find? (·.1 == "r2") = some ("r2", bv r2))
    (hr3 : locals.find? (·.1 == "r3") = some ("r3", bv r3))
    (d5 : ObsExpr W [] locals (u32Add2TailExpr rotExpr) h r h' cs) :
    ∃ (v2 : SourceValue F) (carF : F) (cr : List (Call F)),
      wordOfBytes r0 r1 r2 r3 = c + d ∧
      r = .tuple [wv (c + d), v2] ∧
      ObsExpr W [] (("carry", .field carF) :: ("result", w4 r0 r1 r2 r3) :: locals)
        rotExpr h v2 h' cr := by
  unfold u32Add2TailExpr at d5
  obtain ⟨resV, hres, _, _, dres, d6⟩ := obsLetBind_inv d5
  obtain ⟨rfl, rfl⟩ := obsArray4_vars_inv hr0 hr1 hr2 hr3 dres
  obtain ⟨carV, hcar, _, _, dcar, d7⟩ := obsLetBind_inv d6
  obtain ⟨xdiv, ydiv, hdiv, _, _, dsub, d429, opdiv, -⟩ := dcar.binary_inv
  obtain ⟨xsub, ysub, hsub, _, _, dadd, dcr, opsub, -⟩ := dsub.binary_inv
  obtain ⟨xadd, yadd, hadd, _, _, dcc, dcd, opadd, -⟩ := dadd.binary_inv
  obtain ⟨vc, hc1, _, _, dvc, evc⟩ := obsCall1_inv dcc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) hc_loc) dvc
  obtain ⟨rfl, rfl⟩ := u32_compact_wv evc
  obtain ⟨vd, hd1, _, _, dvd, evd⟩ := obsCall1_inv dcd
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) hd_loc) dvd
  obtain ⟨rfl, rfl⟩ := u32_compact_wv evd
  obtain rfl := binop_add opadd
  obtain ⟨vr, hr1', _, _, dvr, evr⟩ := obsCall1_inv dcr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (v := w4 r0 r1 r2 r3) obs_find_head dvr
  obtain ⟨rfl, rfl⟩ := u32_compact evr
  obtain rfl := binop_sub opsub
  obtain ⟨rfl, rfl, rfl⟩ := d429.literal_inv
  obtain rfl := binop_div base_ne_zero opdiv
  obtain ⟨_, hass, _, _, dass, d8⟩ := obsLetWild_inv d7
  obtain ⟨veq, heq1, _, _, dlhs, drhs⟩ := obsAssertEq_inv dass
  obtain ⟨rfl, rfl, rfl⟩ := drhs.literal_inv
  obtain ⟨xm, ym, hm, _, _, dcv1, dsub1, opmul, -⟩ := dlhs.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcv1
  obtain ⟨xs, ys, hs, _, _, dcv2, dlit1, opsub1, -⟩ := dsub1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcv2
  obtain ⟨rfl, rfl, rfl⟩ := dlit1.literal_inv
  obtain rfl := binop_sub opsub1
  have hzero := binop_mul opmul
  have hc := (Value.field.inj hzero).symm
  have key := (Aiur.Library.U32.add_words_check_iff Aiur.Library.U32.Goldilocks.compatible
    (word_lt c) (word_lt d) (word_lt (wordOfBytes r0 r1 r2 r3))).1
    (by first | exact hc | simpa [Aiur.Library.U32.base] using hc)
  have hw : wordOfBytes r0 r1 r2 r3 = c + d := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add]
    first | rfl | simp [Aiur.Library.U32.base] | simp [Aiur.Library.U32.base, UInt32.size]
  obtain ⟨vs, dargs, rfl⟩ := d8.tuple_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, drot, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (v := w4 r0 r1 r2 r3) (by find_loc) dvres
  have hw4 : w4 r0 r1 r2 r3 = (wv (c + d) : SourceValue F) := by
    rw [← hw, wv_wordOfBytes]
  exact ⟨v2, _, _, hw, congrArg (fun x => Value.tuple [x, v2]) hw4, drot⟩

private theorem obsJoin4_inv {locals : Environment F Nat} {n0 n1 : String}
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, .tuple [.field x0, .field x1]))
    (h1 : locals.find? (·.1 == n1) = some (n1, .tuple [.field y0, .field y1]))
    (d : ObsExpr W [] locals (.call "UInt8::join4" (some []) [.var n0, .var n1]) h r h' cs) :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨v0, v1, h1', h2', _, _, _, d0, d1, evc⟩ := obsCall2_inv d
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 d1
  exact u8_join4 evc

private theorem obsJoin7_inv {locals : Environment F Nat} {n0 n1 : String}
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, .tuple [.field x0, .field x1]))
    (h1 : locals.find? (·.1 == n1) = some (n1, .tuple [.field y0, .field y1]))
    (d : ObsExpr W [] locals (.call "UInt8::join7" (some []) [.var n0, .var n1]) h r h' cs) :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨v0, v1, h1', h2', _, _, _, d0, d1, evc⟩ := obsCall2_inv d
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 d1
  exact u8_join7 evc

private def u32AddXorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  u32Add2TailExpr (.array
    [.call "UInt8::join4" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
     .call "UInt8::join4" (some []) [.var "p0", .var "p1"]])

private def u32AddXorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  u32Add2TailExpr (.array
    [.call "UInt8::join7" (some []) [.var "p0", .var "p1"],
     .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join7" (some []) [.var "p3", .var "p0"]])

/-- **`UInt32::add_xor_rotr12`** computes `(c + d, rotateRight (b ^^^ (c + d)) 12)`. -/
theorem u32_add_xor_rotr12 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add_xor_rotr12" [wv c, wv d, wv b] h r h' cs) :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 12)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt32.add_xor_rotr12.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt32.add_xor_rotr12, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", wv c), ("d", wv d), ("b", wv b)] u32AddXorRotr12Body h r h' cs at d0
  unfold u32AddXorRotr12Body at d0
  obtain ⟨rawV, h1, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, h1a, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, h1b, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1a_eq := obsWordFields_heap (by find_loc) dwfc
  have h1b_eq := obsWordFields_heap (by find_loc) dwfd
  subst h1a_eq h1b_eq
  obtain ⟨r0, _, d2⟩ := obsXorSplit4CheckStep_inv (i := 0) (by decide) (by find_loc) (by find_loc) d1
  obtain ⟨r1, _, d3⟩ := obsXorSplit4CheckStep_inv (i := 1) (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorSplit4CheckStep_inv (i := 2) (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorSplit4CheckStep_inv (i := 3) (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨v2, _, _, hw, rfl, drot⟩ :=
    obsAdd2Tail_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) (by find_loc)
      (by find_loc) d5
  obtain ⟨vs, dargs, rfl⟩ := drot.array_inv
  obtain ⟨j0, js0, m0, _, _, rfl, dj0, a1, -⟩ := dargs.cons_inv
  obtain ⟨j1, js1, m1, _, _, rfl, dj1, a2, -⟩ := a1.cons_inv
  obtain ⟨j2, js2, m2, _, _, rfl, dj2, a3, -⟩ := a2.cons_inv
  obtain ⟨j3, js3, m3, _, _, rfl, dj3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl⟩ := obsJoin4_inv (by find_loc) (by find_loc) dj0
  obtain ⟨rfl, rfl⟩ := obsJoin4_inv (by find_loc) (by find_loc) dj1
  obtain ⟨rfl, rfl⟩ := obsJoin4_inv (by find_loc) (by find_loc) dj2
  obtain ⟨rfl, rfl⟩ := obsJoin4_inv (by find_loc) (by find_loc) dj3
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hw] at hspec
  have hrot : (.tuple [
      .field (((((Blake3.Pure.wordBytes b)[1] ^^^ r1).toNat / 16 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[2] ^^^ r2).toNat % 16) * 16 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[2] ^^^ r2).toNat / 16 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[3] ^^^ r3).toNat % 16) * 16 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[3] ^^^ r3).toNat / 16 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[0] ^^^ r0).toNat % 16) * 16 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[0] ^^^ r0).toNat / 16 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[1] ^^^ r1).toNat % 16) * 16 : Nat) : F))] : SourceValue F) =
      wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 12) := by
    rw [hspec, wv_wordOfBytes]
    simp only [w4, bv]
    congr 1
    simp only [List.cons.injEq, Value.field.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [toNat_ofNat_lt (Aiur.Library.U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
      first | (push_cast; ring) | push_cast | simp
  exact ⟨congrArg (fun x => Value.tuple [wv (c + d), x]) hrot, rfl⟩

/-- **`UInt32::add_xor_rotr7`** computes `(c + d, rotateRight (b ^^^ (c + d)) 7)`. -/
theorem u32_add_xor_rotr7 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::add_xor_rotr7" [wv c, wv d, wv b] h r h' cs) :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 7)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A_Refinement.Blake3World.source) IxVM_A_Refinement.Blake3World.UInt32.add_xor_rotr7.lookup
    (by simp [IxVM_A_Refinement.Blake3World.UInt32.add_xor_rotr7, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", wv c), ("d", wv d), ("b", wv b)] u32AddXorRotr7Body h r h' cs at d0
  unfold u32AddXorRotr7Body at d0
  obtain ⟨rawV, h1, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, h1a, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, h1b, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1a_eq := obsWordFields_heap (by find_loc) dwfc
  have h1b_eq := obsWordFields_heap (by find_loc) dwfd
  subst h1a_eq h1b_eq
  obtain ⟨r0, _, d2⟩ := obsXorSplit7CheckStep_inv (i := 0) (by decide) (by find_loc) (by find_loc) d1
  obtain ⟨r1, _, d3⟩ := obsXorSplit7CheckStep_inv (i := 1) (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorSplit7CheckStep_inv (i := 2) (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorSplit7CheckStep_inv (i := 3) (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨v2, _, _, hw, rfl, drot⟩ :=
    obsAdd2Tail_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc) (by find_loc)
      (by find_loc) d5
  obtain ⟨vs, dargs, rfl⟩ := drot.array_inv
  obtain ⟨j0, js0, m0, _, _, rfl, dj0, a1, -⟩ := dargs.cons_inv
  obtain ⟨j1, js1, m1, _, _, rfl, dj1, a2, -⟩ := a1.cons_inv
  obtain ⟨j2, js2, m2, _, _, rfl, dj2, a3, -⟩ := a2.cons_inv
  obtain ⟨j3, js3, m3, _, _, rfl, dj3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4.nil_inv
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj0
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj1
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj2
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj3
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hw] at hspec
  have hrot : (.tuple [
      .field (((((Blake3.Pure.wordBytes b)[0] ^^^ r0).toNat / 128 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[1] ^^^ r1).toNat % 128) * 2 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[1] ^^^ r1).toNat / 128 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[2] ^^^ r2).toNat % 128) * 2 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[2] ^^^ r2).toNat / 128 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[3] ^^^ r3).toNat % 128) * 2 : Nat) : F)),
      .field (((((Blake3.Pure.wordBytes b)[3] ^^^ r3).toNat / 128 : Nat) : F) +
        (((((Blake3.Pure.wordBytes b)[0] ^^^ r0).toNat % 128) * 2 : Nat) : F))] : SourceValue F) =
      wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 7) := by
    rw [hspec, wv_wordOfBytes]
    simp only [w4, bv]
    congr 1
    simp only [List.cons.injEq, Value.field.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [toNat_ofNat_lt (Aiur.Library.U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
      first | (push_cast; ring) | push_cast | simp
  exact ⟨congrArg (fun x => Value.tuple [wv (c + d), x]) hrot, rfl⟩

/-! ## `Fields`, `UInt64`, `Lists` -/

theorem natCast_small_inj {a b : Nat} (ha : a < 1024) (hb : b < 1024) :
    ((a : F) = (b : F)) ↔ a = b :=
  ⟨IxVM_A.natCast_inj ha hb, fun e => by rw [e]⟩

/-- `Fields::is_zero` of a small natural. -/
theorem fields_isZero {n : Nat} (hn : n < 1024) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Fields::is_zero" [.field (n : F)] h r h' cs) :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  rcases «Fields::is_zero».obs ev with ⟨hv, rfl, rfl, -⟩ | ⟨hne, rfl, rfl, -⟩
  · have : n = 0 := (natCast_small_inj hn (by omega)).1 (by simpa using Value.field.inj hv)
    subst this
    exact ⟨by simp, rfl⟩
  · have : n ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    exact ⟨by simp [this], rfl⟩

end IxVM.Refinement.Ingress

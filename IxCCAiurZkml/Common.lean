import Aiur.Modules
import Aiur.Modules.Emit
import Aiur.Modules.Frontend
import Aiur.Optimized.NativeCorrectness
import Aiur.StepLemmas
import Aiur.Generic.Refinement.Mirror
import Aiur.Library.U8.StaticTables
import Aiur.Library.U32.Goldilocks
import Aiur.Circuit.Stats

/-! # Common Goldilocks, `UInt8` Table-Inversion, and AIR Soundness Utilities (`IxCCAiurZkml.Common`)

Shared algebraic lemmas over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`, exact signed integer
decoding (`decodeSigned`), `UInt8` static-table lookup inversion lemmas, `emitZkmlProgram`
elaborator for emitting prepared `Generic.Program F` constants, and bridges from
`Aiur.Optimized.ModulesArtifact.check_sound` to `Aiur.Generic.SourceSemantics.EvalFn`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables

/-! ## Goldilocks Field Arithmetic & Signed Integer Embedding -/

/-- Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
abbrev modulus : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- Goldilocks prime field `ZMod modulus`. -/
abbrev F : Type := Aiur.Library.U32.Goldilocks.F

/-- Half of the Goldilocks prime (`(p - 1) / 2 = 2^63 - 2^31 = 9223372034707292160`). -/
abbrev halfModulus : Nat := modulus / 2

theorem modulus_eq : modulus = 18446744069414584321 := rfl

theorem halfModulus_eq : halfModulus = 9223372034707292160 := rfl

/-- Injectivity of `Nat.cast : Nat → F` on `[0, modulus)`. -/
theorem natCast_inj {a b : Nat} (ha : a < modulus) (hb : b < modulus)
    (h : (a : F) = (b : F)) : a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a b modulus).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

theorem natCast_eq_zero_iff {a : Nat} (ha : a < modulus) : (a : F) = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact natCast_inj ha (by decide) (by simpa using h)
  · rintro rfl; simp

/-- Canonical signed decoding of a Goldilocks field element into `[-(p-1)/2, (p-1)/2]`. -/
def decodeSigned (x : F) : Int :=
  if x.val ≤ halfModulus then (x.val : Int) else (x.val : Int) - (modulus : Int)

theorem decodeSigned_intCast {z : Int} (hlo : -(halfModulus : Int) ≤ z)
    (hhi : z ≤ (halfModulus : Int)) : decodeSigned (z : F) = z := by
  unfold decodeSigned
  have hm : modulus = 18446744069414584321 := rfl
  have hhm : halfModulus = 9223372034707292160 := rfl
  by_cases hnn : 0 ≤ z
  · lift z to Nat using hnn
    have hle : z ≤ halfModulus := by omega
    have hlt : z < modulus := by omega
    have hval : ((z : Nat) : F).val = z := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [Int.cast_natCast, hval, hle, ↓reduceIte]
  · have hneg : z < 0 := by omega
    set k : Nat := (-z).toNat
    have hk : z = -(k : Int) := by omega
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ halfModulus := by omega
    have hk_le_m : k ≤ modulus := by omega
    have hmk : modulus - k < modulus := by omega
    have hcast : (z : F) = ((modulus - k : Nat) : F) := by
      rw [hk, Int.cast_neg, Int.cast_natCast]
      have hsum : ((modulus - k : Nat) : F) + (k : F) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hk_le_m, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    have hval : (z : F).val = modulus - k := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hmk]
    have hnotle : ¬ (modulus - k ≤ halfModulus) := by omega
    rw [hval, ite_eq_right hnotle]
    omega

theorem intCast_inj {a b : Int}
    (ha1 : -(halfModulus : Int) ≤ a) (ha2 : a ≤ (halfModulus : Int))
    (hb1 : -(halfModulus : Int) ≤ b) (hb2 : b ≤ (halfModulus : Int))
    (h : (a : F) = (b : F)) : a = b := by
  have := congrArg decodeSigned h
  rwa [decodeSigned_intCast ha1 ha2, decodeSigned_intCast hb1 hb2] at this

theorem bool_of_mul_sub_one {b : F} (h : b * (b - 1) = 0) : b = 0 ∨ b = 1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem bool_of_mul_one_sub {b : F} (h : b * (1 - b) = 0) : b = 0 ∨ b = 1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1).symm

theorem carry2_of_cubic {c : F} (h : c * (c - 1) * (c - 2) = 0) :
    c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases mul_eq_zero.mp h with h01 | h2
  · rcases bool_of_mul_sub_one h01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

theorem two_ne_zero : (2 : F) ≠ 0 := by
  intro h
  have := natCast_inj (a := 2) (b := 0) (by decide) (by decide) (by simpa using h)
  omega

theorem four_ne_zero : (4 : F) ≠ 0 := by
  intro h
  have := natCast_inj (a := 4) (b := 0) (by decide) (by decide) (by simpa using h)
  omega

theorem pow2_32_ne_zero : (4294967296 : F) ≠ 0 := by
  intro h
  have := natCast_inj (a := 4294967296) (b := 0) (by decide) (by decide) (by simpa using h)
  omega

/-! ## Pointer-Free `Represents` Inversion & `ModulesArtifact.check_sound` Bridge -/

theorem represents_field_inv {rom : ROM F} {heap : Heap F} {v : SourceValue F} {x : F}
    (h : Represents rom heap v (.field x)) : v = .field x := by
  cases h; rfl

theorem represents_list_fields_inv {rom : ROM F} {heap : Heap F}
    {ss : List (SourceValue F)} {xs : List F}
    (h : List.Forall₂ (Represents rom heap) ss (xs.map Value.field)) :
    ss = xs.map Value.field := by
  induction xs generalizing ss with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | cons hhead htail =>
      rw [represents_field_inv hhead, ih htail, List.map_cons]

theorem represents_tuple_fields_inv {rom : ROM F} {heap : Heap F} {v : SourceValue F}
    {xs : List F} (h : Represents rom heap v (.tuple (xs.map Value.field))) :
    v = .tuple (xs.map Value.field) := by
  cases h with
  | tuple items => exact congrArg Value.tuple (represents_list_fields_inv items)

/-- Lift `Optimized.ModulesArtifact.check_sound` directly to `Generic.SourceSemantics.EvalFn`
when the output is a field element. -/
theorem modulesArtifact_check_sound_field {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : Optimized.ModulesArtifact prepared)
    {rom : WireROM F} {name : String} {args : List (SourceValue F)} {outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.check rom name wires output rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some (.field outF)) :
    ∃ entry heap, prepared.find? name = some entry ∧
      EvalFn prepared.environment.source.world entry.resolved.name args [] (.field outF) heap := by
  obtain ⟨value, heap, ⟨entry, hfind, _, heap', hev⟩, hrep⟩ :=
    compiled.check_sound checked arguments decoded
  obtain rfl := represents_field_inv hrep
  exact ⟨entry, heap', hfind, hev⟩

/-- Lift `Optimized.GenericArtifact.check_sound` directly to `Generic.SourceSemantics.EvalFn`
when the output is a field element. -/
theorem genericArtifact_check_sound_field {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {name : String} {args : List (SourceValue F)} {outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom ⟨name, wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ heap, EvalFn source.world name args [] (.field outF) heap := by
  obtain ⟨value, heap, ⟨_, heap', hev⟩, hrep⟩ :=
    compiled.check_sound checked arguments decoded
  obtain rfl := represents_field_inv hrep
  exact ⟨heap', hev⟩

/-! ## Generic `EvalFn` Map-Call Inversion & `UInt8` Static Table Lemmas -/

/-- Any `EvalFn` call to a static map (not a function in `s.program`) evaluates `lookupMap`
on `s.tables`, returns `row.toValue`, and leaves the heap unchanged. -/
theorem evalFn_map_lookup_inv {s : Generic.Source F} {name : String}
    (hfn : s.program.sourceFunction? name = none)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (ev : EvalFn s.world name args before result after) :
    ∃ row : Constant F, lookupMap s.tables name args = .ok row ∧
      result = (row.toValue : SourceValue F) ∧ after = before := by
  have hprep : ∀ {types locals expr}, s.world.prepare name args = .ok (types, locals, expr) →
      ∃ row : Constant F, lookupMap s.tables name args = .ok row ∧
        types = [] ∧ locals = [] ∧ expr = constantExpr row := by
    intro types locals expr h
    simp only [Generic.Source.world, Generic.sourceWorld, hfn] at h
    cases hlook : lookupMap s.tables name args with
    | error e => simp [hlook, bind, Except.bind] at h
    | ok row =>
      simp only [hlook, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨row, rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  cases ev with
  | intro p body =>
    obtain ⟨row, hlook, rfl, rfl, rfl⟩ := hprep p
    obtain ⟨rfl, rfl⟩ := constant_inv s.world row body
    exact ⟨row, hlook, rfl, rfl⟩
  | returned p body =>
    obtain ⟨row, _, rfl, rfl, rfl⟩ := hprep p
    exact (OpenSource.EvalExit.hasControl (OpenSource.exit_of_closed body)
      (constantExpr_closed row).noControl).elim

/-- Lookup a static map in `U8.StaticTables.coreTables`. -/
def fromFieldMap : Aiur.MapDecl := coreTables.maps[0]'(by decide)
def rawBitDecompMap : Aiur.MapDecl := coreTables.maps[1]'(by decide)
def rangePairMap : Aiur.MapDecl := coreTables.maps[2]'(by decide)
def rawXorMap : Aiur.MapDecl := coreTables.maps[3]'(by decide)
def rawXorSplit7Map : Aiur.MapDecl := coreTables.maps[8]'(by decide)
def rawSumByteMap : Aiur.MapDecl := coreTables.maps[9]'(by decide)

theorem find_fromFieldMap : coreTables.findMap? "UInt8::from_field" = some fromFieldMap := by
  decide +kernel

theorem find_rawBitDecompMap :
    coreTables.findMap? "UInt8::raw_bit_decomposition" = some rawBitDecompMap := by
  decide +kernel

theorem find_rangePairMap : coreTables.findMap? "UInt8::range_pair" = some rangePairMap := by
  decide +kernel

theorem find_rawXorMap : coreTables.findMap? "UInt8::raw_xor" = some rawXorMap := by
  decide +kernel

theorem find_rawXorSplit7Map :
    coreTables.findMap? "UInt8::raw_xor_split7" = some rawXorSplit7Map := by
  decide +kernel

theorem find_rawSumByteMap : coreTables.findMap? "UInt8::raw_sum_byte" = some rawSumByteMap := by
  decide +kernel

theorem lookup_fromField_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::from_field" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧ (row.toValue : SourceValue F) = .field (a : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::from_field" = some map at found
  rw [find_fromFieldMap, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows fromFieldMap = byteInputsTable.rows.zip byteValuesTable.rows := by
    simp only [Aiur.Program.mapRows,
      show fromFieldMap.input = "UInt8::byte_inputs" from rfl,
      show fromFieldMap.output = "UInt8::byte_values" from rfl,
      find_byteInputs, find_byteValues]
  change (key, row) ∈ coreTables.mapRows fromFieldMap at mem
  rw [rows] at mem
  simp only [byteInputsTable, byteValuesTable, List.map_map] at mem
  obtain ⟨a, ha, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at ha
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, ha, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_rawBitDecomp_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::raw_bit_decomposition" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧
      (row.toValue : SourceValue F) =
        .tuple ((List.range 8).map fun i => .field (((a / 2 ^ i) % 2 : Nat) : F)) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::raw_bit_decomposition" = some map at found
  rw [find_rawBitDecompMap, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows rawBitDecompMap = byteInputsTable.rows.zip byteBitsTable.rows := by
    simp only [Aiur.Program.mapRows,
      show rawBitDecompMap.input = "UInt8::byte_inputs" from rfl,
      show rawBitDecompMap.output = "UInt8::byte_bits" from rfl,
      find_byteInputs, find_byteBits]
  change (key, row) ∈ coreTables.mapRows rawBitDecompMap at mem
  rw [rows] at mem
  simp only [byteInputsTable, byteBitsTable, List.map_map] at mem
  obtain ⟨a, ha, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at ha
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  refine ⟨a, ha, hv.symm, ?_⟩
  simp [Constant.toValue, Value.mapAddress, coreLeaf, List.map_map, Function.comp_def]

theorem lookup_rangePair_inv {v1 v2 : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::range_pair" [v1, v2] = .ok row) :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      (row.toValue : SourceValue F) = .tuple [] := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::range_pair" = some map at found
  rw [find_rangePairMap, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows rangePairMap = pairInputsTTable.rows.zip pairUnitsTable.rows := by
    simp only [Aiur.Program.mapRows,
      show rangePairMap.input = "UInt8::pair_inputs" from rfl,
      show rangePairMap.output = "UInt8::pair_units" from rfl,
      find_pairInputsT, find_pairUnits]
  change (key, row) ∈ coreTables.mapRows rangePairMap at mem
  rw [rows] at mem
  simp only [pairInputsTTable, pairUnitsTable, List.map_map] at mem
  obtain ⟨⟨a, b⟩, hp, hkr⟩ := mem_zip_map_iff.mp mem
  simp only [pairInputs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, b, ha, hb, hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_rawXor_inv {v1 v2 : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::raw_xor" [v1, v2] = .ok row) :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      (row.toValue : SourceValue F) = .field ((Nat.xor a b : Nat) : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::raw_xor" = some map at found
  rw [find_rawXorMap, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows rawXorMap = pairInputsTTable.rows.zip pairXorsTable.rows := by
    simp only [Aiur.Program.mapRows,
      show rawXorMap.input = "UInt8::pair_inputs" from rfl,
      show rawXorMap.output = "UInt8::pair_xors" from rfl,
      find_pairInputsT, find_pairXors]
  change (key, row) ∈ coreTables.mapRows rawXorMap at mem
  rw [rows] at mem
  simp only [pairInputsTTable, pairXorsTable, List.map_map] at mem
  obtain ⟨⟨a, b⟩, hp, hkr⟩ := mem_zip_map_iff.mp mem
  simp only [pairInputs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, b, ha, hb, hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_rawXorSplit7_inv {v1 v2 : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::raw_xor_split7" [v1, v2] = .ok row) :
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      (row.toValue : SourceValue F) = .tuple [
        .field ((Nat.xor a b / 128 : Nat) : F),
        .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::raw_xor_split7" = some map at found
  rw [find_rawXorSplit7Map, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows rawXorSplit7Map =
      pairInputsTTable.rows.zip pairXorParts7Table.rows := by
    simp only [Aiur.Program.mapRows,
      show rawXorSplit7Map.input = "UInt8::pair_inputs" from rfl,
      show rawXorSplit7Map.output = "UInt8::pair_xor_parts7" from rfl,
      find_pairInputsT, find_pairXorParts7]
  change (key, row) ∈ coreTables.mapRows rawXorSplit7Map at mem
  rw [rows] at mem
  simp only [pairInputsTTable, pairXorParts7Table, List.map_map] at mem
  obtain ⟨⟨a, b⟩, hp, hkr⟩ := mem_zip_map_iff.mp mem
  simp only [pairInputs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, b, ha, hb, hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_rawSumByte_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "UInt8::raw_sum_byte" [v] = .ok row) :
    ∃ s : Nat, s < 768 ∧ v = .field (s : F) ∧
      (row.toValue : SourceValue F) = .field ((s % 256 : Nat) : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change coreTables.findMap? "UInt8::raw_sum_byte" = some map at found
  rw [find_rawSumByteMap, Option.some.injEq] at found
  subst found
  have rows : coreTables.mapRows rawSumByteMap = sumInputsTable.rows.zip sumBytesTable.rows := by
    simp only [Aiur.Program.mapRows,
      show rawSumByteMap.input = "UInt8::sum_inputs" from rfl,
      show rawSumByteMap.output = "UInt8::sum_bytes" from rfl,
      find_sumInputs, find_sumBytes]
  change (key, row) ∈ coreTables.mapRows rawSumByteMap at mem
  rw [rows] at mem
  simp only [sumInputsTable, sumBytesTable, sumPairs, Aiur.Library.Carry.rows, List.map_map] at mem
  obtain ⟨s, hs, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hs
  simp only [Function.comp, coreRow, coreLeaf, List.map, Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨s, hs, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

/-! ## Generic `EvalExpr` Inversion Helpers for Straight-Line Circuits -/

theorem evalExpr_assertEq_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {a : Assertion} {lhs rhs : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world types locals (.builtin (.assertEq a) [lhs, rhs]) before result after) :
    ∃ x middle y,
      EvalExpr world types locals lhs before x middle ∧
      EvalExpr world types locals rhs middle y after ∧
      x = y ∧ result = .tuple [] := by
  obtain ⟨x, middle, y, hl, hr, hop⟩ := (Generic.SourceSemantics.evalExpr_assertEq_iff).mp h
  unfold evalAssertEq at hop
  split at hop
  · split at hop
    · cases hop; exact ⟨x, middle, y, hl, hr, by assumption, rfl⟩
    · cases hop
  · cases hop

theorem evalExpr_index_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Generic.Expr F} {i : Nat} {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world types locals (.index e i) before result after) :
    ∃ input, EvalExpr world types locals e before input after ∧
      projectValue input i = .ok result := by
  cases h with
  | index v p => exact ⟨_, v, p⟩

theorem evalExpr_project_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Generic.Expr F} {i : Nat} {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world types locals (.project e i) before result after) :
    ∃ input, EvalExpr world types locals e before input after ∧
      projectValue input i = .ok result := by
  cases h with
  | project v p => exact ⟨_, v, p⟩

theorem evalExpr_neg_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world types locals (.neg e) before result after) :
    ∃ x : F, EvalExpr world types locals e before (.field x) after ∧ result = .field (-x) := by
  obtain ⟨input, he, hop⟩ := (Generic.SourceSemantics.evalExpr_neg_iff).mp h
  cases input with
  | field x =>
    simp only [evalNeg, Except.ok.injEq] at hop
    exact ⟨x, he, hop.symm⟩
  | tuple _ | construct _ _ _ | ptr _ _ => simp [evalNeg] at hop

/-! ## Compositional Straight-Line Evaluation Helpers (`ComputesAt`) -/

/-- `e`, evaluated at `h` under `locals` in `world`, always returns `.field u` without mutating `h`. -/
def ComputesAt (world : World F) (h : Heap F) (locals : Environment F Nat)
    (e : Generic.Expr F) (u : F) : Prop :=
  ∀ r h', EvalExpr world [] locals e h r h' → r = .field u ∧ h' = h

section Computes
variable {world : World F} {h : Heap F} {locals : Environment F Nat}

theorem computes_lit (c : F) : ComputesAt world h locals (.literal c) c := by
  intro r h' ev; exact ev.literal_inv

theorem computes_var {n : String} {u : F}
    (hn : locals.find? (·.1 == n) = some (n, .field u)) :
    ComputesAt world h locals (.var n) u := by
  intro r h' ev
  obtain ⟨hl, rfl⟩ := ev.var_inv
  rw [hn] at hl; cases hl; exact ⟨rfl, rfl⟩

theorem computes_add {e1 e2 : Generic.Expr F} {a b : F}
    (ha : ComputesAt world h locals e1 a) (hb : ComputesAt world h locals e2 b) :
    ComputesAt world h locals (.binary .add e1 e2) (a + b) := by
  intro r h' ev
  obtain ⟨x, y, m, hl, hr, hop⟩ := ev.binary_inv
  obtain ⟨rfl, rfl⟩ := ha x m hl
  obtain ⟨rfl, rfl⟩ := hb y h' hr
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

theorem computes_sub {e1 e2 : Generic.Expr F} {a b : F}
    (ha : ComputesAt world h locals e1 a) (hb : ComputesAt world h locals e2 b) :
    ComputesAt world h locals (.binary .sub e1 e2) (a - b) := by
  intro r h' ev
  obtain ⟨x, y, m, hl, hr, hop⟩ := ev.binary_inv
  obtain ⟨rfl, rfl⟩ := ha x m hl
  obtain ⟨rfl, rfl⟩ := hb y h' hr
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

theorem computes_mul {e1 e2 : Generic.Expr F} {a b : F}
    (ha : ComputesAt world h locals e1 a) (hb : ComputesAt world h locals e2 b) :
    ComputesAt world h locals (.binary .mul e1 e2) (a * b) := by
  intro r h' ev
  obtain ⟨x, y, m, hl, hr, hop⟩ := ev.binary_inv
  obtain ⟨rfl, rfl⟩ := ha x m hl
  obtain ⟨rfl, rfl⟩ := hb y h' hr
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

theorem computes_div {e1 e2 : Generic.Expr F} {a b : F} (hb0 : b ≠ 0)
    (ha : ComputesAt world h locals e1 a) (hb : ComputesAt world h locals e2 b) :
    ComputesAt world h locals (.binary .div e1 e2) (a / b) := by
  intro r h' ev
  obtain ⟨x, y, m, hl, hr, hop⟩ := ev.binary_inv
  obtain ⟨rfl, rfl⟩ := ha x m hl
  obtain ⟨rfl, rfl⟩ := hb y h' hr
  simp only [evalBinOp, hb0, ↓reduceIte, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

theorem computes_neg {e : Generic.Expr F} {a : F}
    (ha : ComputesAt world h locals e a) :
    ComputesAt world h locals (.neg e) (-a) := by
  intro r h' ev
  obtain ⟨x, hx, rfl⟩ := evalExpr_neg_inv ev
  obtain ⟨hfx, rfl⟩ := ha (.field x) h' hx
  cases hfx; exact ⟨rfl, rfl⟩

theorem computes_idx_field {n : String} {xs : List F} {i : Nat} {u : F}
    (hn : locals.find? (·.1 == n) = some (n, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some u) :
    ComputesAt world h locals (.index (.var n) i) u := by
  intro r h' ev
  obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv ev
  obtain ⟨hl, rfl⟩ := hv.var_inv
  rw [hn] at hl; cases hl
  simp only [projectValue, List.getElem?_map, hi, Option.map_some, pure, Except.pure,
    Except.ok.injEq] at hp
  exact ⟨hp.symm, rfl⟩

end Computes

/-- Extract an exact list of `n` field elements from a well-typed `Constant F` of type
`Ty.tuple (List.replicate n .field)`. -/
theorem constant_typed_field_tuple {enums : String → Option Aiur.EnumDecl}
    {n : Nat} {c : Constant F}
    (h : Generic.hasType enums (.tuple (List.replicate n .field)) c = true) :
    ∃ xs : List F, xs.length = n ∧ (c.toValue : SourceValue F) = .tuple (xs.map Value.field) := by
  simp only [Generic.hasType, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htype, _⟩ := h
  cases c with
  | field _ | ptr _ _ | construct _ _ _ => simp [Value.type] at htype
  | tuple cs =>
    simp only [Value.type, Aiur.Ty.tuple.injEq] at htype
    have haux : ∀ (k : Nat) (ds : List (Constant F)),
        ds.map Value.type = List.replicate k Aiur.Ty.field →
        ∃ xs : List F, xs.length = k ∧
          (ds.map (Value.mapAddress Empty.elim) : List (SourceValue F)) =
            xs.map (fun x => (Value.field x : SourceValue F)) := by
      intro k
      induction k with
      | zero =>
        intro ds hds
        cases ds with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons _ _ => simp at hds
      | succ k ih =>
        intro ds hds
        cases ds with
        | nil => simp at hds
        | cons d ds' =>
          simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at hds
          cases d with
          | field x =>
            obtain ⟨xs, hlen, hmap⟩ := ih ds' hds.2
            exact ⟨x :: xs, by simp [hlen], by simp [Value.mapAddress, hmap]⟩
          | ptr _ _ | tuple _ | construct _ _ _ => simp [Value.type] at hds
    obtain ⟨xs, hlen, hmap⟩ := haux n cs htype
    exact ⟨xs, hlen, by simp only [Constant.toValue, Value.mapAddress]; exact congrArg Value.tuple hmap⟩

theorem constant_typed_field_tuple8 {enums : String → Option Aiur.EnumDecl} {c : Constant F}
    (h : Generic.hasType enums
      (.tuple [.field, .field, .field, .field, .field, .field, .field, .field]) c = true) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : F,
      (c.toValue : SourceValue F) =
        .tuple [.field b0, .field b1, .field b2, .field b3,
                .field b4, .field b5, .field b6, .field b7] := by
  obtain ⟨xs, hlen, hval⟩ := constant_typed_field_tuple (n := 8) h
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hval⟩

/-- Kernel-friendly lookup lemma for non-generic (`typeParams = []`) functions in an emitted program. -/
theorem sourceFunction?_of_mem_plain {p : Generic.Program F}
    (hd : (p.functions.map (·.name)).Nodup)
    {f : Generic.Function F} (hf : f ∈ p.functions) (htypes : f.typeParams = [])
    (hplain : Generic.Instance.ofSymbol f.name = .ok ⟨f.name, []⟩) :
    p.sourceFunction? f.name =
      some { types := [],
             params := f.params.map fun (n, pt) => (n, (pt.subst []).toCore),
             body := f.body } := by
  simp [Generic.Program.sourceFunction?, hplain, Except.toOption,
    Generic.Program.findFunction?_of_mem hd hf, htypes, Generic.arguments,
    pure, Except.pure, bind, Except.bind]

/-- Kernel-friendly non-membership lemma showing a static map name is not a function in `p`. -/
theorem sourceFunction?_none_of_not_mem {p : Generic.Program F} {name : String}
    (hplain : Generic.Instance.ofSymbol name = .ok ⟨name, []⟩)
    (hnot : name ∉ p.functions.map (·.name)) :
    p.sourceFunction? name = none := by
  have hfind : p.findFunction? name = none := by
    cases hf : p.findFunction? name with
    | none => rfl
    | some f =>
      unfold Generic.Program.findFunction? at hf
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have heq : f.name = name := eq_of_beq hpred
      exact absurd (List.mem_map.mpr ⟨f, hmem, heq⟩) hnot
  simp [Generic.Program.sourceFunction?, hplain, hfind, Except.toOption, bind]

/-! ## AIR Column / Degree / Lookup Summary -/

/-- Aggregate AIR resource totals across all chips in a compiled `Circuit.System`. -/
structure AirTotals where
  chips : Nat
  columns : Nat
  maxChipColumns : Nat
  maxConstraintDegree : Nat
  callLookups : Nat
  romLookups : Nat
  maxLookupDegree : Nat
  tableRows : Nat
  deriving Repr, BEq

/-- Compute exact AIR statistics for any compiled `Circuit.System`. -/
def airTotals (system : Circuit.System F) : AirTotals :=
  let init : AirTotals := ⟨0, 0, 0, 0, 0, 0, 0,
    system.tables.foldl (fun acc t => acc + t.rows.length) 0⟩
  system.stats.foldl (fun acc s => {
    chips := acc.chips + 1
    columns := acc.columns + s.columns
    maxChipColumns := max acc.maxChipColumns s.columns
    maxConstraintDegree := max acc.maxConstraintDegree s.maxConstraintDegree
    callLookups := acc.callLookups + s.callLookups
    romLookups := acc.romLookups + s.romLookups
    maxLookupDegree := max acc.maxLookupDegree s.maxLookupDegree
    tableRows := acc.tableRows
  }) init

def AirTotals.format (label : String) (t : AirTotals) : String :=
  s!"{label}: chips={t.chips}, total_cols={t.columns}, max_chip_cols={t.maxChipColumns}, " ++
  s!"max_deg={t.maxConstraintDegree}, call_lookups={t.callLookups}, rom_lookups={t.romLookups}, " ++
  s!"max_lookup_deg={t.maxLookupDegree}, table_rows={t.tableRows}"

/-! ## Prepared Source Emitter Helper (`emitZkmlProgram`) -/

section Elab
open Lean Elab Command

private def emitZkmlProgramWith (quoteField : ToExpr F) (ns : Name) (program : Generic.Program F)
    (assembledTables : List (Generic.Table F)) (useU8Tables : Bool) : CommandElabM Unit := do
  let _ : ToExpr F := quoteField
  let fieldType := mkConst ``IxCCAiurZkml.F
  let functionType := mkApp (mkConst ``Generic.Function) fieldType
  let emitDef (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
    liftCoreM <| addAndCompile (.defnDecl {
      name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
    liftCoreM <| enableRealizationsForConst name
  let mut fnExprs : Array Lean.Expr := #[]
  for func in program.functions do
    let parts := func.name.splitOn "::"
    let fnName := parts.foldl Name.str ns
    emitDef fnName functionType (toExpr func)
    fnExprs := fnExprs.push (mkConst fnName)
  let fnList := fnExprs.foldr
    (fun f tail => mkApp3 (mkConst ``List.cons [0]) functionType f tail)
    (mkApp (mkConst ``List.nil [0]) functionType)
  let tablesExpr : Lean.Expr :=
    if useU8Tables then
      mkConst ``Aiur.Library.U8.StaticTables.genericTables
    else
      toExpr assembledTables
  let sections : List (String × Lean.Expr × Lean.Expr) := [
    ("functions", mkApp (mkConst ``List [0]) functionType, fnList),
    ("enums", toTypeExpr (List Generic.EnumDecl), toExpr program.enums),
    ("structs", toTypeExpr (List Generic.StructDecl), toExpr program.structs),
    ("tables", mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.Table) fieldType), tablesExpr),
    ("maps", toTypeExpr (List Generic.MapDecl), toExpr program.maps),
    ("aliases", toTypeExpr (List Generic.AliasDecl), toExpr program.aliases),
    ("consts", mkApp (mkConst ``List [0]) (mkApp (mkConst ``Generic.ConstDecl) fieldType),
      toExpr program.consts)
  ]
  for (sName, sType, sVal) in sections do
    emitDef (ns.str sName) sType sVal
  let progVal := mkAppN (mkConst ``Generic.Program.mk) #[fieldType,
    mkConst (ns.str "functions"), mkConst (ns.str "enums"), mkConst (ns.str "structs"),
    mkConst (ns.str "tables"), mkConst (ns.str "maps"), mkConst (ns.str "aliases"),
    mkConst (ns.str "consts")]
  emitDef (ns.str "program") (mkApp (mkConst ``Generic.Program) fieldType) progVal

/-- Emit a prepared `Generic.Program F` (sharing `U8.StaticTables.genericTables` when
`useU8Tables = true`, or keeping its own small tables when `useU8Tables = false`) as
clean Lean definitions under namespace `ns`. -/
def emitZkmlProgram (ns : Name) (modProg : Modules.Program F) (entries : List String)
    (useU8Tables : Bool) : CommandElabM Unit := Modules.Frontend.uncounted do
  let prep : Except String (Generic.Source F × List (Generic.Table F)) := do
    Modules.checkTemplates modProg
    let (world, _) ← Modules.collect modProg entries
    Modules.checkWorld modProg world
    entries.forM (Modules.checkEntryInputs modProg world)
    let assembly ← Modules.assemble modProg world
    let headers :=
      if useU8Tables then
        { assembly.program with
          tables := assembly.program.tables.map fun t => { t with rows := [] } }
      else assembly.program
    let source ← Generic.prepareWithKey ZMod.val headers
    for e in entries do
      let resolved ← Modules.resolveName modProg (.mk "" []) [] assembly.instances e
      source.checkEntry resolved.name
    return (source, assembly.program.tables)
  let (source, assembledTables) ← ofExcept prep
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``IxCCAiurZkml.F) (fun x : F => x.val))
  emitZkmlProgramWith quoteField ns source.program assembledTables useU8Tables

end Elab

end IxCCAiurZkml

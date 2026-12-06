import IxCCAiur.Compression.Refine.StarkVerifier.OodArith
import Ix.Cert.MultiStarkSource.Leaf
import Ix.IxVM.Refinement.Deserialize

/-! # The byte comparison `UInt8::less_than` (`Refine.StarkVerifier`)

`UInt8::less_than(a, b)` is the borrow of the map `UInt8::raw_sub`, a lookup in the byte-pair
tables: a derivation exists only for bytes `a`, `b`, and its result is `1` exactly when
`a < b` (`less_than_spec`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Deserialize (mem_zip_map_iff)

theorem find_rawSubMap :
    IxVM.coreTables.findMap? "UInt8::raw_sub" = some IxVM.Refinement.TagN.rawSubMap := by
  decide +kernel

/-- **Any successful `UInt8::raw_sub` map call** is on two bytes `a`, `b`, returns
`((a - b) mod 256, [a < b])` and leaves the heap. -/
theorem rawSub_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall IxVM.source.tables "UInt8::raw_sub" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
        .field ((if a < b then 1 else 0 : Nat) : F)] := by
  unfold mapCall at hm
  cases looked : lookupMap IxVM.source.tables "UInt8::raw_sub" [v1, v2] with
  | error _ => simp [looked] at hm
  | ok row =>
    simp only [looked, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨hrow, rfl⟩
    subst hrow
    obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
    change IxVM.coreTables.findMap? "UInt8::raw_sub" = some map at found
    rw [find_rawSubMap, Option.some.injEq] at found
    subst found
    have rows : IxVM.coreTables.mapRows IxVM.Refinement.TagN.rawSubMap =
        IxVM.pairInputsTTable.rows.zip IxVM.pairSubsTable.rows := by
      simp only [Aiur.Program.mapRows,
        show IxVM.Refinement.TagN.rawSubMap.input = "UInt8::pair_inputs" from rfl,
        show IxVM.Refinement.TagN.rawSubMap.output = "UInt8::pair_subs" from rfl,
        IxVM.find_pairInputsT, IxVM.find_pairSubs]
    change (key, row) ∈ IxVM.coreTables.mapRows IxVM.Refinement.TagN.rawSubMap at mem
    rw [rows] at mem
    simp only [IxVM.pairInputsTTable, IxVM.pairSubsTable, List.map_map] at mem
    obtain ⟨p, hp, hkr⟩ := mem_zip_map_iff.mp mem
    rcases p with ⟨a, b⟩
    simp only [IxVM.pairInputs, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hp
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
    simp only [Function.comp, IxVM.coreRow, IxVM.coreLeaf, List.map,
      Prod.mk.injEq] at hkr
    rcases hkr with ⟨rfl, rfl⟩
    have hv := Aiur.Value.toConstant_spec extracted
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    rcases hv with ⟨rfl, rfl⟩
    refine ⟨rfl, a, b, ha, hb, rfl, rfl, ?_⟩
    simp [Constant.toValue, Value.mapAddress]

/-- `UInt8::raw_sub` is a map of the byte tables, not a function. -/
theorem rawSub_none :
    MultiStarkSource.Aggregate.source.program.sourceFunction? "UInt8::raw_sub" = none :=
  Program.sourceFunction?_of_key
    (MultiStarkSource.Aggregate.mapKeys_fresh _
      (List.getElem_mem (l := MultiStarkSource.Aggregate.maps) (n := 5) (by decide)))
    (head_ne_of_bytes (by decide +kernel))

/-- **`UInt8::less_than(a, b)`** on field elements is a check that both are bytes, and is `1`
exactly when `a < b`. -/
theorem less_than_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::less_than" [x, y] h r h' cs) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ x = .field (a : F) ∧ y = .field (b : F) ∧
      r = .field ((if a < b then 1 else 0 : Nat) : F) := by
  obtain ⟨_, e1, -⟩ := MultiStarkSource.Aggregate.Obs.«UInt8::less_than».obs ob
  obtain ⟨m, _, w, x_borrow, e2, rfl, rfl, -⟩ := MultiStarkSource.Aggregate.Obs.«UInt8::raw_lt».obs e1
  have hm := e2.erase.map_row rawSub_none
  obtain ⟨rfl, a, b, ha, hb, rfl, rfl, hw⟩ := rawSub_mapCall_inv hm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hw
  obtain ⟨-, rfl⟩ := hw
  exact ⟨rfl, a, b, ha, hb, rfl, rfl, rfl⟩

end Refine.StarkVerifier

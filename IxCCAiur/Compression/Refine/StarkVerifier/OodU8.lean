import IxCCAiur.Compression.Refine.StarkVerifier.OodArith
import Ix.Cert.MultiStarkSource.Leaf
import Aiur.Library.U8.StaticTables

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

theorem find_rawSubMap :
    Aiur.Library.U8.StaticTables.coreTables.findMap? "UInt8::raw_sub" =
      some Aiur.Library.U8.StaticTables.rawSubMap :=
  Aiur.Library.U8.StaticTables.find_rawSubMap

/-- **Any successful `UInt8::raw_sub` map call** is on two bytes `a`, `b`, returns
`((a - b) mod 256, [a < b])` and leaves the heap. -/
theorem rawSub_mapCall_inv {v1 v2 w : SourceValue F} {h h' : Heap F}
    (hm : mapCall MultiStarkSource.Aggregate.source.tables "UInt8::raw_sub" [v1, v2] h = some (w, h')) :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) ∧
      w = .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
        .field ((if a < b then 1 else 0 : Nat) : F)] :=
  Aiur.Library.U8.StaticTables.rawSub_mapCall_inv hm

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

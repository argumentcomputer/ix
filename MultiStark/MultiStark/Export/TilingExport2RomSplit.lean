import MultiStark.Export.TilingExport2

/-!
ROM split of the compact tables (`"rom_groups"` of `tiling_export2`).

One chip with a call receive and three ROM sends, of word counts 1, 2 and 15
(the last chunked), lowered at width 16 into a one-shard system. Its ROM rows,
`(1, 5)`, `(2, 3)` and `(15, 2)`, are laid out as one
`Compact.ofRoms` table or split by `ofRomSlices` into several, and checked by
`checkTables`; `checkRomGroups` accepts exactly the groups covering every
address once.
-/

open Aiur.Tiling Aiur.Tiling.Periodic Aiur.Tiling.TilingExport2

namespace TilingRomSplit

abbrev P : Nat := 7919
local instance : Fact (Nat.Prime P) := ⟨by norm_num⟩
abbrev Fq := ZMod P
local instance : Hashable Fq := ⟨fun x => hash x.val⟩

def W : Nat := 16

def romChip : Circuit Fq where
  width := 26
  constraints := []
  lookups := [⟨.var 0, [.const 1, .const 9, .var 1]⟩,
    ⟨.var 2, [.const 2, .const 1, .var 3, .var 4]⟩,
    ⟨.var 5, [.const 2, .const 2, .var 6, .var 7, .var 8]⟩,
    ⟨.var 9, .const 2 :: .const 15 :: (List.range 16).map (.var <| 10 + ·)⟩]

def sharded : Option (Sharded Fq) := (tile2 ZMod.val W [(romChip, none)] [1] 1).toOption

def roms : List (Nat × Nat) := [(1, 5), (2, 3), (15, 2)]

def check (tables : List (Compact Fq)) : Bool :=
  match sharded with
  | some S => checkTables S ZMod.val tables
  | none => false

def whole : List RomSlice := [⟨1, 0, 5⟩, ⟨2, 0, 3⟩, ⟨15, 0, 2⟩]

def groupA : List RomSlice := [⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨15, 1, 1⟩]
def groupB : List RomSlice := [⟨15, 0, 1⟩, ⟨1, 2, 3⟩]

def accepted (groups : List (List RomSlice)) : Bool := (checkRomGroups roms groups).toBool

#guard sharded.isSome

-- One group covering everything is `Compact.ofRoms`.
#guard (ofRomSlices W whole : Compact Fq).nFixed == (Compact.ofRoms W roms : Compact Fq).nFixed
#guard (ofRomSlices W whole : Compact Fq).parts.map (fun q => (q.tag, q.sub, q.key, q.payload, q.lens)) ==
  (Compact.ofRoms W roms : Compact Fq).parts.map (fun q => (q.tag, q.sub, q.key, q.payload, q.lens))
#guard accepted [whole]
#guard check [Compact.ofRoms W roms]
#guard check [ofRomSlices W whole]
#guard (ofRomSlices W whole : Compact Fq).rows == 5 + 3 + 2 * 2

-- A two-group split is accepted, in either order.
#guard accepted [groupA, groupB]
#guard check [ofRomSlices W groupA, ofRomSlices W groupB]
#guard check [ofRomSlices W groupB, ofRomSlices W groupA]

-- An address in two tables is rejected by `checkTables`.
#guard !check [ofRomSlices W groupA, ofRomSlices W (groupB ++ [⟨1, 1, 1⟩])]
#guard !check [ofRomSlices W groupA, ofRomSlices W [⟨2, 2, 1⟩]]
#guard !check [ofRomSlices W groupA, ofRomSlices W [⟨15, 1, 1⟩]]
#guard !check [ofRomSlices W whole, ofRomSlices W whole]

-- Groups missing or double-covering an address are refused by the exporter.
def refusal (groups : List (List RomSlice)) : String :=
  match checkRomGroups roms groups with
  | .error e => e
  | .ok () => ""

def refusedWith (groups : List (List RomSlice)) (what : String) : Bool :=
  ((refusal groups).splitOn what).length > 1

#guard refusedWith [groupA] "width 1 addresses [2, 5) are not covered"
#guard refusedWith [groupA, [⟨15, 0, 1⟩, ⟨1, 2, 2⟩]] "width 1 addresses [4, 5) are not covered"
#guard refusedWith [groupA, [⟨15, 0, 1⟩, ⟨1, 3, 2⟩]] "width 1 addresses [2, 3) are not covered"
#guard refusedWith [groupA, groupB, [⟨1, 4, 1⟩]] "width 1 addresses [4, 5) are covered twice"
#guard refusedWith [groupA, groupB ++ [⟨15, 1, 1⟩]] "width 15 addresses [1, 2) are covered twice"
#guard refusedWith [groupA, [⟨15, 0, 1⟩, ⟨1, 1, 4⟩]] "width 1 addresses [1, 2) are covered twice"
#guard refusedWith [groupA, [⟨15, 0, 1⟩, ⟨1, 2, 4⟩]] "beyond its capacity 5"
#guard refusedWith [groupA, groupB, [⟨3, 0, 1⟩]] "width 3, which has no ROM"
#guard refusedWith [groupA, groupB, []] "group 2 is empty"
#guard refusedWith [groupA, groupB ++ [⟨1, 5, 0⟩]] "empty slice"
#guard refusedWith [] "width 1 addresses [0, 5) are not covered"
#guard (checkRomGroups [(1, 2), (1, 2)] [[⟨1, 0, 2⟩]]).toBool == false

end TilingRomSplit

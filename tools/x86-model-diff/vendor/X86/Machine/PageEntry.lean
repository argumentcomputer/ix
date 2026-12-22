-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The levels of the page-table tree and the fields of an entry. SDM 3A 5.3 to 5.5, APM 2 5.4.1. -/

@[expose] public section
namespace X86

/-- `pt` tables hold the entries for the smallest pages. -/
inductive PageLevel
  | pt | pd | pdpt | pml4 | pml5
  /-- The four entries above `pd` for 32-bit addresses. They have no rights or accessed flag. -/
  | paePdpt
  /-- Tables of 4-byte entries. -/
  | pt32 | pd32
  deriving DecidableEq

/-- An entry at this level decides `2 ^ shift` bytes. -/
def PageLevel.shift : PageLevel → Nat
  | .pt | .pt32 => 12
  | .pd => 21
  | .pd32 => 22
  | .pdpt | .paePdpt => 30
  | .pml4 => 39
  | .pml5 => 48

def PageLevel.below : PageLevel → Option PageLevel
  | .pt | .pt32 => none
  | .pd => some .pt
  | .pdpt | .paePdpt => some .pd
  | .pml4 => some .pdpt
  | .pml5 => some .pml4
  | .pd32 => some .pt32

/-- The address bits that index a table. -/
def PageLevel.indexBits : PageLevel → Nat
  | .paePdpt => 2
  | .pt32 | .pd32 => 10
  | _ => 9

def PageLevel.is32 (level : PageLevel) : Bool := level == .pt32 || level == .pd32

def PageLevel.entryBytes (level : PageLevel) : Nat := if level.is32 then 4 else 8

/-- A 4-byte entry is the lower half. -/
abbrev PageEntry := Bits 64

namespace PageEntry

/-- The bytes that an entry at `level` has, with zeros above. -/
def trim (e : PageEntry) (level : PageLevel) : PageEntry :=
  if level.is32 then Bits.zext 64 (Bits.zext 32 e) else e

abbrev present (e : PageEntry) : Bool := Bits.bit e 0
abbrev writable (e : PageEntry) : Bool := Bits.bit e 1
abbrev user (e : PageEntry) : Bool := Bits.bit e 2
abbrev accessed (e : PageEntry) : Bool := Bits.bit e 5
abbrev dirty (e : PageEntry) : Bool := Bits.bit e 6
/-- Above `pt`: the entry maps a large page instead of naming a table. -/
abbrev large (e : PageEntry) : Bool := Bits.bit e 7
abbrev global (e : PageEntry) : Bool := Bits.bit e 8
abbrev noExecute (e : PageEntry) : Bool := Bits.bit e 63
abbrev key (e : PageEntry) : Bits 4 := Bits.slice e 59 4

/-- The address held in bits `low` to 51. -/
def frame (e : PageEntry) (low : Nat) : Nat := Bits.field e low (52 - low) * 2 ^ low

/-- A 4 MiB page of 32-bit paging has address bits 32 to 39 in bits 13 to 20 of its entry. -/
def pageBase (e : PageEntry) (level : PageLevel) : Nat :=
  match level with
  | .pd32 => Bits.field e 13 8 * 2 ^ 32 + Bits.field e 22 10 * 2 ^ 22
  | _ => e.frame level.shift

/-- The index of the memory type of the table this entry names. -/
def tableType (e : PageEntry) : Nat := Bits.field e 3 2

/-- The index of the page's memory type. Its top bit, PAT, is bit 7 of the entry for a 4 KiB page
and bit 12 for a larger one. SDM 3A 5.9.2. -/
def pageType (e : PageEntry) (level : PageLevel) : Nat :=
  e.tableType + 4 * Bits.field e (if level.shift == 12 then 7 else 12) 1

def setAccessed (e : PageEntry) : PageEntry := e ||| 0x20#64

/-- Also sets the accessed flag. -/
def setDirty (e : PageEntry) : PageEntry := e ||| 0x60#64

end PageEntry
end X86

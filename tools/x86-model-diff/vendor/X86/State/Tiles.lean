-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! AMX tiles: eight matrices of up to 16 rows of 64 bytes. SDM 1 ch. 19. -/

@[expose] public section
namespace X86

/-- A tile register. -/
structure TReg where
  number : Bits 3
  deriving DecidableEq, Hashable

structure Tile where
  rowCount : Bits 8
  rowBytes : Bits 16
  row : Table (Bits 4) (Bits 512)

structure Tiles where
  /-- Zero when tiles are not configured. -/
  palette : Bits 8
  /-- Where an interrupted load or store resumes. -/
  startRow : Bits 8
  tile : Table TReg Tile

def Tiles.initial : Tiles :=
  { palette := 0#8, startRow := 0#8, tile := Table.const ⟨0#8, 0#16, Table.const 0#512⟩ }

def Tiles.withRows (s : Tiles) (t : TReg) (rows : Table (Bits 4) (Bits 512)) : Tiles :=
  { s with tile := s.tile.set t { s.tile.get t with row := rows } }

/-- The configuration as it is laid out in memory. SDM 2A LDTILECFG. -/
def Tiles.config (s : Tiles) : Bits 512 :=
  let widths := Bits.ofLanes 128 16 fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).rowBytes
  let heights := Bits.ofLanes 64 8 fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).rowCount
  ((Bits.zext 512 (s.startRow ++ s.palette)).splice 128 widths).splice 384 heights

def Tiles.withConfig (s : Tiles) (x : Bits 512) : Tiles :=
  { palette := x.lane 8 0, startRow := x.lane 8 1
    tile := Table.ofFn fun t =>
      ⟨x.lane 8 (48 + t.number.toNat), x.lane 16 (8 + t.number.toNat), (s.tile.get t).row⟩ }

def Tile.fits (t : Tile) : Bool :=
  Bits.ule t.rowCount 16#8 && Bits.ule t.rowBytes 64#16 &&
    (t.rowCount == 0#8) == (t.rowBytes == 0#16)

/-- Whether `x` is a valid configuration for palette 1, the only one with tiles. -/
def Tiles.configures (x : Bits 512) : Bool :=
  let s := Tiles.initial.withConfig x
  s.palette == 1#8 && s.config == x &&
    (List.range 8).all fun t => (s.tile.get ⟨Bits.ofNat 3 t⟩).fits

def Tile.element (t : Tile) (row column : Nat) : Bits 32 :=
  (t.row.get (Bits.ofNat 4 row)).lane 32 column

def Tile.columns (t : Tile) : Nat := t.rowBytes.toNat / 4

/-- Configured, with rows of whole 32-bit elements. -/
def Tile.usable (t : Tile) : Bool := t.rowCount != 0#8 && t.rowBytes.toNat % 4 == 0

end X86

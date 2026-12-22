-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table
public import X86.Base.Size

/-! Addresses, and values laid out in memory. -/

@[expose] public section
namespace X86

abbrev PAddr := Nat

abbrev pageBytes : Nat := 4096

/-- The size of a cache line. -/
abbrev lineBytes : Nat := 64

/-- The address of each byte of an access. Data accesses list the lowest byte first. -/
abbrev Loc := List PAddr

/-- A value as wide as a location. -/
abbrev Loc.Value (loc : Loc) := Bits (8 * loc.length)

/-- Bytes with their addresses. -/
abbrev Bytes := List (PAddr × Byte)

/-- One byte of a read-modify-write. -/
structure ByteUpdate where
  addr : PAddr
  (old new : Byte)

abbrev Contents := Table PAddr Byte

variable {n : Nat}

def overlap (l m : Loc) : Bool := l.any (m.contains ·)

def Loc.place (loc : Loc) (v : Bits n) : Bytes := loc.zipIdx.map fun x => (x.1, v.lane 8 x.2)

def Loc.change (loc : Loc) (old new : Bits n) : List ByteUpdate :=
  loc.zipIdx.map fun x => ⟨x.1, old.lane 8 x.2, new.lane 8 x.2⟩

def Bytes.loc (bytes : Bytes) : Loc := bytes.map (·.1)

def oldBytes (changes : List ByteUpdate) : Bytes := changes.map fun c => (c.addr, c.old)

def newBytes (changes : List ByteUpdate) : Bytes := changes.map fun c => (c.addr, c.new)

/-- The byte at `a` after writing `bytes` over `b`. -/
def byteAfter (a : PAddr) (b : Byte) (bytes : Bytes) : Byte :=
  bytes.foldl (fun b x => if a == x.1 then x.2 else b) b

def Contents.holds (t : Contents) (bytes : Bytes) : Bool := bytes.all fun x => t.get x.1 == x.2

def Contents.write (t : Contents) (bytes : Bytes) : Contents :=
  bytes.foldl (fun t x => t.set x.1 x.2) t

def Contents.read (t : Contents) (n : Nat) (loc : Loc) : Bits n := Bits.ofBytes n (loc.map t.get)

/-- Bits `width - 1` to 63 are all equal, as in a linear address of `width` bits. -/
abbrev canonicalAt (width : Nat) (la : Bits 64) : Bool :=
  la >>> (width - 1) == 0#64 || ~~~la >>> (width - 1) == 0#64

def Size32Up.wrap (width : Size32Up) (x : Bits 64) : Bits 64 :=
  Bits.zext 64 (Bits.zext width.size.bits x)

end X86

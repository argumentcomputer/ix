-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Where each state component lies in a save area. Components are numbered, and a 64-bit word
is a set of them. Components 0 and 1 share the first 512 bytes, a 64-byte header follows, and
CPUID describes the rest. SDM 1 13.2 and 13.4, APM 2 11.5.3. -/

@[expose] public section
namespace X86

def saveLeaf : Nat := 0xD
def mxcsrStart : Nat := 24
def headerStart : Nat := 512
def headerEnd : Nat := 576

def CpuModel.componentSize (c : CpuModel) (i : Nat) : Nat := (c.cpuid saveLeaf i).eax.toNat

/-- The bits of XCR0 that may be set. -/
def CpuModel.reportedComponents (c : CpuModel) : Bits 64 :=
  (c.cpuid saveLeaf 0).edx ++ (c.cpuid saveLeaf 0).eax

/-- Leaves out any that a hypervisor lists but gives no size. -/
def CpuModel.userComponents (c : CpuModel) : Bits 64 :=
  c.reportedComponents &&&
    Bits.ofFlags 64 ((List.range 63).map fun i => (i, i <ᵇ 2 || c.componentSize i != 0))

def CpuModel.supervisorComponents (c : CpuModel) : Bits 64 :=
  (c.cpuid saveLeaf 1).edx ++ (c.cpuid saveLeaf 1).ecx

/-- Those that XFD can disable. -/
def CpuModel.disableable (c : CpuModel) : Bits 64 :=
  Bits.ofFlags 64 ((List.range' 2 61).map fun i => (i, (c.cpuid saveLeaf i).ecx.bit 2))

/-- The set with component 18 alone. -/
def tileDataOnly : Bits 64 := 1#64 <<< 18

/-- Where component `i` starts if packed at or after `free`. -/
def CpuModel.packAt (c : CpuModel) (i free : Nat) : Nat :=
  if (c.cpuid saveLeaf i).ecx.bit 1 then (free + 63) / 64 * 64 else free

inductive XsaveFormat
  | standard
  /-- Only the `present` components take room. -/
  | compacted (present : Bits 64)

namespace XsaveFormat

def isCompacted : XsaveFormat → Bool
  | standard => false
  | compacted _ => true

/-- The second word of the header. -/
def toBits : XsaveFormat → Bits 64
  | standard => 0#64
  | compacted present => present.setBit 63 true

def ofBits (x : Bits 64) : XsaveFormat := if x.msb then compacted (x.setBit 63 false) else standard

/-- The members of `set` below `bound` that lie after the header. -/
def extended (set : Bits 64) (bound : Nat) : List Nat := (List.range' 2 (bound - 2)).filter set.bit

def extendedOffset (c : CpuModel) (i : Nat) : XsaveFormat → Nat
  | standard => (c.cpuid saveLeaf i).ebx.toNat
  | compacted present =>
    c.packAt i
      ((extended present i).foldl (fun free j => c.packAt j free + c.componentSize j) headerEnd)

def offset (l : XsaveFormat) (c : CpuModel) (i : Nat) : Nat :=
  if i <ᵇ 2 then 0 else l.extendedOffset c i

def holds (i : Nat) : XsaveFormat → Bool
  | standard => true
  | compacted present => present.bit i

/-- The length of the area up to the last of `set` that it holds. -/
def extent (l : XsaveFormat) (c : CpuModel) (set : Bits 64) : Nat :=
  let held := (extended set 63).filter fun i => l.holds i
  (held.map fun i => l.offset c i + c.componentSize i).foldl max headerEnd

end XsaveFormat
end X86

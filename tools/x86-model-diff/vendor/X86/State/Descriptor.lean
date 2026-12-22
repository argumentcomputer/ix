-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs

/-! The fields of an 8-byte descriptor. SDM 3A 3.4.5, APM 2 4.7 and 4.8. -/

@[expose] public section
namespace X86

structure Descriptor where
  bits : Bits 64

namespace Descriptor

def accessed (d : Descriptor) : Bool := d.bits.bit 40

def setAccessed (d : Descriptor) : Descriptor := ⟨d.bits.setBit 40 true⟩

def isSystem (d : Descriptor) : Bool := !d.bits.bit 44

def present (d : Descriptor) : Bool := d.bits.bit 47

def dpl (d : Descriptor) : Bits 2 := d.bits.slice 45 2

/-- The type field with the bit above it, so tables and gates are below 16. -/
def type (d : Descriptor) : Bits 5 := d.bits.slice 40 5

def localTable : Bits 5 := 2#5

def taskGate : Bits 5 := 5#5

def availableTask : Bits 5 := 9#5

def busyTask : Bits 5 := 11#5

def callGate : Bits 5 := 12#5

def interruptGate : Bits 5 := 14#5

def trapGate : Bits 5 := 15#5

/-- `wanted` is a 32-bit type. Outside long mode its 16-bit form, which is 8 lower, also matches. -/
def hasType (d : Descriptor) (r : Regs) (wanted : Bits 5) : Bool :=
  d.type == wanted || (!r.efer.lma && d.type ||| 8#5 == wanted)

def systemSize (d : Descriptor) : Size16To32 := if d.bits.bit 43 then .b32 else .b16

def isTable (d : Descriptor) (r : Regs) : Bool :=
  [localTable, availableTask, busyTask].any (d.hasType r)

def isTaskGate (d : Descriptor) (r : Regs) : Bool := !r.efer.lma && d.type == taskGate

/-- The segment a gate leads to. -/
def gateSelector (d : Descriptor) : Selector := .ofBits (d.bits.slice 16 16)

def gateSize (d : Descriptor) (r : Regs) : Size := if r.efer.lma then .b64 else d.systemSize.size

/-- The offset a gate leads to. A gate has an `upper` 8 bytes only in long mode. -/
def gateTarget (d : Descriptor) (r : Regs) (upper : Descriptor) : Bits 64 :=
  let offset := upper.bits.slice 0 32 ++ d.bits.slice 48 16 ++ d.bits.slice 0 16
  Bits.zext 64 (Bits.zext (d.gateSize r).bits offset)

def codeSize (d : Descriptor) : CodeSize :=
  match d.bits.bit 53, d.bits.bit 54 with
  | false, false => .code16
  | false, true => .code32
  | true, false => .code64
  | true, true => .reserved

def kind (d : Descriptor) : SegmentKind :=
  if d.bits.bit 43 then .codeSegment d.codeSize (d.bits.bit 41) (d.bits.bit 42)
  else .dataSegment (d.bits.bit 54) (d.bits.bit 41) (d.bits.bit 42)

def limit (d : Descriptor) : Bits 32 :=
  let units := d.bits.slice 48 4 ++ d.bits.slice 0 16
  if d.bits.bit 55 then units ++ Bits.allOnes 12 else Bits.zext 32 units

/-- A, AVL and G, and L for data. For code, L is part of `kind`. -/
def spareBits (d : Descriptor) : Bits 16 :=
  let always := Segment.accessedBit ||| Segment.availableBit ||| Segment.granularBit
  d.bits.slice 40 16 &&& if d.bits.bit 43 then always else always ||| Segment.longBit

def segment (d : Descriptor) (s : Selector) : Segment :=
  { selector := s, base := Bits.zext 64 (d.bits.slice 56 8 ++ d.bits.slice 16 24)
    limit := d.limit, kind := d.kind, dpl := d.dpl
    spareBits := d.spareBits ||| Segment.accessedBit }

def systemSegment (d : Descriptor) (s : Selector) : SystemSegment :=
  ⟨s, ⟨(d.segment s).base, d.limit⟩, d.bits.slice 40 16⟩

end Descriptor

def Selector.table (s : Selector) (r : Regs) : SystemTable :=
  if s.isLocal then r.ldtr.table else r.gdtr.table

end X86

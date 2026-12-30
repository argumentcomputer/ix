-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Size

/-! A segment is a window on memory with a type and a privilege level. A program names one by a
selector, an index into a table of descriptors; loading a segment register copies the descriptor.
SDM 3A 3.4, APM 2 4.5 to 4.8. -/

@[expose] public section
namespace X86

/-- The privilege level of the kernel. -/
@[simp] abbrev ring0 : Bits 2 := 0#2

/-- The privilege level of user code. -/
@[simp] abbrev ring3 : Bits 2 := 3#2

/-! ## Selectors -/

structure Selector where
  index : Bits 13
  /-- Indexes the local table rather than the global one. -/
  isLocal : Bool
  /-- The requested privilege level. -/
  rpl : Bits 2

def Selector.toBits (s : Selector) : Bits 16 := s.index ++ Bits.ofBool 1 s.isLocal ++ s.rpl

def Selector.ofBits (x : Bits 16) : Selector :=
  { index := x.slice 3 13, isLocal := x.bit 2, rpl := x.slice 0 2 }

def Selector.null (rpl : Bits 2) : Selector := ⟨0#13, false, rpl⟩

def Selector.isNull (s : Selector) : Bool := s.index == 0#13 && !s.isLocal

/-- The selector `k` entries further on. -/
def Selector.plus (s : Selector) (k : Bits 13) : Selector := { s with index := s.index + k }

/-- Code at level `cpl` may use a descriptor of level `dpl` through `s`. -/
def visibleAt (cpl : Bits 2) (s : Selector) (dpl : Bits 2) : Bool :=
  Bits.ule s.rpl dpl && Bits.ule cpl dpl

/-! ## Segments -/

/-- `reserved` has both the 32-bit and the 64-bit flag set. -/
inductive CodeSize | code16 | code32 | code64 | reserved
  deriving DecidableEq

inductive SegmentKind
  /-- Loaded from a null selector. -/
  | unusable
  /-- Conforming code runs at its caller's privilege level. -/
  | codeSegment (size : CodeSize) (readable conforming : Bool)
  /-- `big` selects 32-bit rather than 16-bit stack offsets. -/
  | dataSegment (big writable expandsDown : Bool)

structure Segment where
  selector : Selector
  base : Bits 64
  limit : Bits 32
  kind : SegmentKind
  /-- The privilege level of the descriptor. -/
  dpl : Bits 2
  /-- Bits 40 to 55 of the descriptor, less those that the fields above hold. All 16 if a host
  loaded an unusable or system segment. A host can read them back. -/
  spareBits : Bits 16

namespace Segment

/-- The bit A of `spareBits`. AVL, L and G follow. -/
def accessedBit : Bits 16 := 0x0001#16

def availableBit : Bits 16 := 0x1000#16
def longBit : Bits 16 := 0x2000#16
def granularBit : Bits 16 := 0x8000#16

def null (rpl : Bits 2) : Segment :=
  { selector := .null rpl, base := 0#64, limit := 0#32, kind := .unusable, dpl := rpl
    spareBits := 0#16 }

/-- Starts at address 0 and has the largest limit. -/
def flat (kind : SegmentKind) (s : Selector) (dpl : Bits 2) : Segment :=
  { selector := s, base := 0#64, limit := Bits.allOnes 32, kind := kind, dpl := dpl
    spareBits := accessedBit ||| granularBit }

def flatCode64 (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.codeSegment .code64 (readable := true) (conforming := false)) s dpl

def flatCode32 (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.codeSegment .code32 (readable := true) (conforming := false)) s dpl

def flatData (s : Selector) (dpl : Bits 2) : Segment :=
  flat (.dataSegment (big := true) (writable := true) (expandsDown := false)) s dpl

/-- 64 KB of writable data, as after a reset. -/
def initial (s : Selector) (base : Bits 64) : Segment :=
  { selector := s, base := base, limit := 0xFFFF#32
    kind := .dataSegment (big := false) (writable := true) (expandsDown := false)
    dpl := ring0, spareBits := accessedBit }

/-- Every segment in virtual-8086 mode. -/
def v86 (s : Selector) : Segment :=
  { initial s (Bits.zext 64 (s.toBits ++ 0#4)) with dpl := ring3 }

def isCode (s : Segment) : Bool :=
  match s.kind with
  | .codeSegment _ _ _ => true
  | _ => false

/-- In the 8086 modes CS may hold a data segment, whose width then gives the size. -/
def codeSize (s : Segment) : CodeSize :=
  match s.kind with
  | .codeSegment size _ _ => size
  | .dataSegment big _ _ => if big then .code32 else .code16
  | .unusable => .code16

def conforming (s : Segment) : Bool :=
  match s.kind with
  | .codeSegment _ _ conforming => conforming
  | _ => false

def readable (s : Segment) : Bool :=
  match s.kind with
  | .unusable => false
  | .codeSegment _ readable _ => readable
  | .dataSegment _ _ _ => true

def writable (s : Segment) : Bool :=
  match s.kind with
  | .dataSegment _ writable _ => writable
  | _ => false

def big (s : Segment) : Bool :=
  match s.kind with
  | .dataSegment big _ _ => big
  | .codeSegment size _ _ => size == .code32 || size == .reserved
  | .unusable => false

end Segment

def Segment.usableAt (d : Segment) (cpl : Bits 2) : Bool :=
  d.conforming || visibleAt cpl d.selector d.dpl

/-- Whether the segment can run at level `cpl`. -/
def Segment.runsAt (d : Segment) (cpl : Bits 2) : Bool :=
  if d.conforming then Bits.ule d.dpl cpl else d.dpl == cpl

/-- The offsets from `first` to `last` are inside the segment. -/
def Segment.contains (s : Segment) (first last : Nat) : Bool :=
  match s.kind with
  | .dataSegment big _ true => s.limit.toNat <ᵇ first && last <ᵇ (if big then 2 ^ 32 else 2 ^ 16)
  | _ => last ≤ᵇ s.limit.toNat

/-! ## System tables and entry points -/

/-- A table in memory that the processor reads for itself; `limit` is its last offset. -/
structure SystemTable where
  base : Bits 64
  limit : Bits 32

/-- A system table whose base and limit software loads directly. SDM 3A 2.4, APM 2 4.6. -/
structure TableRegister where
  base : Bits 64
  limit : Bits 16

def TableRegister.table (t : TableRegister) : SystemTable := ⟨t.base, Bits.zext 32 t.limit⟩

/-- A system table that was itself named by a selector. -/
structure SystemSegment where
  selector : Selector
  table : SystemTable
  /-- Bits 40 to 55 of the descriptor as loaded, before LTR marks it busy. A host can read them. -/
  accessRights : Bits 16

def SystemSegment.present (s : SystemSegment) : Bool := s.accessRights.bit 7

/-- A host may have left a code or read-only data segment here. -/
def SystemSegment.readOnly (s : SystemSegment) : Bool :=
  s.accessRights.bit 4 && (s.accessRights.bit 3 || !s.accessRights.bit 1)

/-- Loaded from a null selector. -/
def SystemSegment.empty (s : Selector) : SystemSegment := ⟨s, ⟨0#64, 0#32⟩, 0#16⟩

/-- A task-state segment. Outside long mode its slots have this size. -/
structure Tss extends SystemSegment where
  size : Size16To32

/-- The selectors SYSCALL and SYSRET start from, and the entry point outside long mode. -/
structure Star where
  (user kernel : Selector)
  legacyEntry : Bits 32

def Star.toBits (s : Star) : Bits 64 := s.user.toBits ++ s.kernel.toBits ++ s.legacyEntry

def Star.ofBits (x : Bits 64) : Star :=
  { user := .ofBits (x.slice 48 16), kernel := .ofBits (x.slice 32 16)
    legacyEntry := x.slice 0 32 }

/-- Where SYSENTER enters the kernel. -/
structure Sysenter where
  cs : Selector
  (rsp rip : Bits 64)
  /-- Unused bits above the selector. -/
  spare : Bits 16

end X86

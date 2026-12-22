-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Debug registers: four breakpoints on linear addresses or ports, and the reasons for the last
debug exception. SDM 3B 20.2 and 20.4.1, APM 2 13.1.1 and 13.1.7. -/

@[expose] public section
namespace X86

structure Dr6 where
  hits : Bits 4
  /-- Cleared when a bus lock traps. -/
  noBusLock : Bool
  /-- A guarded debug register was accessed. -/
  bd : Bool
  /-- A single step ended. -/
  bs : Bool
  /-- A task whose TSS has the T bit set was entered. -/
  bt : Bool
  /-- Cleared when the exception came inside a transaction. -/
  noTransaction : Bool

/-- Most unused bits read as one. -/
def Dr6.toBits (d : Dr6) : Bits 64 :=
  0xFFFE07F0#64 ||| Bits.zext 64 d.hits ||| Bits.ofFlags 64
    [(11, d.noBusLock), (13, d.bd), (14, d.bs), (15, d.bt), (16, d.noTransaction)]

def Dr6.ofBits (x : Bits 64) : Dr6 :=
  { hits := x.slice 0 4, noBusLock := x.bit 11, bd := x.bit 13, bs := x.bit 14, bt := x.bit 15
    noTransaction := x.bit 16 }

structure Dr7 where
  /-- Two bits for each breakpoint. -/
  enables : Bits 8
  /-- A fifth pair, which has no effect. -/
  exact : Bits 2
  /-- Breakpoints inside transactions are reported. -/
  rtm : Bool
  /-- Any access to a debug register faults. -/
  gd : Bool
  /-- A kind and a length for each breakpoint. -/
  conditions : Bits 16

def Dr7.toBits (d : Dr7) : Bits 64 :=
  let middle := Bits.ofFlags 6 [(0, true), (1, d.rtm), (3, d.gd)]
  Bits.zext 64 (d.conditions ++ middle ++ d.exact ++ d.enables)

def Dr7.ofBits (x : Bits 64) : Dr7 :=
  { enables := x.slice 0 8, exact := x.slice 8 2, rtm := x.bit 11, gd := x.bit 13
    conditions := x.slice 16 16 }

/-- The low bit of each pair holds for one task. Clear it in the first `pairs`. -/
def Dr7.clearLocal (d : Dr7) (pairs : Nat) : Dr7 :=
  .ofBits (d.toBits &&& ~~~Bits.ofFlags 64 ((List.range pairs).map (2 * ·, true)))

inductive BreakpointKind | off | code | memory | port
  deriving DecidableEq

def Dr7.kind (d : Dr7) (i : Nat) : BreakpointKind :=
  let condition := d.conditions.lane 4 i
  if d.enables.lane 2 i == 0#2 then .off
  else if condition.bit 0 then .memory
  else if condition.bit 1 then .port
  else .code

def Dr7.enabled (d : Dr7) : Bits 4 :=
  Bits.ofFlags 4 ((List.range 4).map fun i => (i, d.kind i != .off))

/-- The watched bytes, by the two length bits. -/
def Dr7.length (d : Dr7) (i : Nat) : Nat := [1, 2, 8, 4].getD (d.conditions.field (4 * i + 2) 2) 1

def Dr7.watchesReads (d : Dr7) (i : Nat) : Bool := d.conditions.bit (4 * i + 1)

/-- Whether a trap for memory or port breakpoints is due. -/
inductive PendingBreakpoint
  | no | perhaps
  /-- Due, but the hits are forgotten. -/
  | unnamed
  | matched (hits : Bits 4)
  deriving DecidableEq

def PendingBreakpoint.hits : PendingBreakpoint → Bits 4
  | .matched hits => hits
  | _ => 0#4

/-- The debug-control MSR. -/
structure DebugCtl where
  /-- The last branches are recorded. -/
  lbr : Bool
  /-- The trap flag steps to the next branch, not the next instruction. -/
  btf : Bool
  /-- Locking the bus outside the kernel traps. -/
  bld : Bool
  /-- Bits 3 to 63, which are kept but have no effect here. -/
  stored : Bits 61

def DebugCtl.toBits (c : DebugCtl) : Bits 64 :=
  c.stored ++ Bits.ofFlags 3 [(0, c.lbr), (1, c.btf), (2, c.bld)]

def DebugCtl.ofBits (x : Bits 64) : DebugCtl :=
  { lbr := x.bit 0, btf := x.bit 1, bld := x.bit 2, stored := x.slice 3 61 }

def DebugCtl.afterDebugException (c : DebugCtl) : DebugCtl :=
  { c with lbr := false, btf := false }

structure Debug where
  address : Table (Bits 2) (Bits 64)
  dr6 : Dr6
  dr7 : Dr7
  /-- Address bits that AMD leaves out of the comparison. -/
  mask : Table (Bits 2) (Bits 32)
  debugCtl : DebugCtl

def Debug.initial : Debug :=
  { address := Table.const 0#64, dr7 := .ofBits 0#64, mask := Table.const 0#32
    debugCtl := .ofBits 0#64
    dr6 := { Dr6.ofBits 0#64 with noBusLock := true, noTransaction := true } }

def Debug.watching (d : Debug) (w : BreakpointKind) : List Nat :=
  (List.range 4).filter fun i => d.dr7.kind i == w

end X86

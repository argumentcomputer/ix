-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.SegmentLoad

/-! Outside long mode, a task-state segment is an array of 16- or 32-bit slots: a link to the
calling task, a stack for each of levels 0 to 2, and the registers of the task while it is
suspended. SDM 3A 10.2.1 and 10.6, APM 2 12.2.4. -/

@[expose] public section
namespace X86
open Sem

/-- The I/O map base address of a 32-bit or 64-bit task-state segment. -/
def SystemTable.ioMapBase (tss : SystemTable) : Sem (Bits 16) :=
  tss.read 16 0x66 (.generalProtection .zero)

/-- A VM entry loads the register under any selector. SDM 3C 29.3.2.2. -/
def Regs.taskUnloaded (r : Regs) : Bool := r.tr.selector.isNull && !r.virt.inVmxGuest

/-- The protection fault of an instruction that names a selector. -/
abbrev Selector.refused (s : Selector) : Exception := .generalProtection ⟨.segment s, false⟩

/-- Another processor may have taken the task since it was checked. Only SDM 3A 11.1.2.1 says
that the bit is tested as it is set. -/
def Sem.markTaskBusy (s : Selector) : Sem Unit := do
  when (← markBusy s true) (maybe (raise s.refused))

namespace Tss

/-- Either size before the register is first loaded; only APM 2 14.1.3 names a size. VMLOAD can
load one that is not present, which matters outside 64-bit mode. -/
def current : Sem Tss := do
  let t := (← regs).tr
  stuckIf (!t.present && (← regs).efer.svme && !(← regs).in64BitMode)
  if (← regs).taskUnloaded then do pure { t with size := ← anyOf .b32 [.b16] } else pure t

abbrev bits (t : Tss) : Nat := t.size.size.bits

def invalidTss (t : Tss) : Exception := .invalidTss ⟨.segment t.selector, false⟩

def locate (t : Tss) (slot n : Nat) (kind : AccessKind) : Sem Loc :=
  t.table.locate (slot * (t.bits / 8)) (n / 8) kind t.invalidTss

def read (t : Tss) (slot : Nat) : Sem (Bits 64) := do
  pure (Bits.zext 64 (← load t.bits (← t.locate slot t.bits .read)))

def write (t : Tss) (slot : Nat) (v : Bits 64) : Sem Unit := do
  store (← t.locate slot t.bits .write) (Bits.zext t.bits v)

def readSelector (t : Tss) (slot : Nat) : Sem Selector := do
  pure (.ofBits (← load 16 (← t.locate slot 16 .read)))

/-- A selector need not fill its slot. -/
def writeSelector (t : Tss) (slot : Nat) (s : Selector) : Sem Unit := do
  if ← anyBool then store (← t.locate slot 16 .write) s.toBits else t.write slot (← padded s)

def enterStack : Sem Unit := do
  let t ← current
  let slot := 2 * (← regs).cpl.toNat + 1
  let (early, ss) ← if ← quirk .taskSelectorFirst then do
      let x ← inTurn .systemChecksReorder (t.readSelector (slot + 1)) (t.read slot)
      pure (x.2, x.1)
    else inTurn .systemChecksReorder (t.read slot) (t.readSelector (slot + 1))
  whenShownIf .taskSelectorFillsSlot (t.size == .b32) (void (t.read (slot + 1)))
  setSegment .ss (← onFault (loadStack ss) fun e => raise e.inTask)
  let rsp ← loadLate early (t.read slot)
  if ← showsIf .gateLoadsWideStack (stackBits (← regs) == 16) then setGpr .rsp rsp
  else setStack rsp

end Tss

/-- Long mode may refuse a 16-bit task. AMD has one, under a null selector, until the register is
first loaded. APM 2 12.2.2 and 14.1.3. -/
def Sem.longModeTask (external : Bool) : Sem SystemTable := do
  let t := (← regs).tr
  let code : ErrorCode := ⟨.segment t.selector, external⟩
  whenShownIf .narrowTaskRefused (t.size == .b16 || (← regs).taskUnloaded) do
    maybe (raise (.invalidTss code))
    raise (.generalProtection (← anyOf code [⟨.none, external⟩]))
  pure t.table

/-- In long mode a task holds a stack pointer for each level from byte 4, and dedicated ones,
numbered 1 to 7, from byte 36. -/
def Tss.levelSlot (cpl : Bits 2) : Nat := 4 + 8 * cpl.toNat
def Tss.dedicatedSlot (stack : Bits 3) : Nat := 28 + 8 * stack.toNat

/-- A stack pointer that the task holds in long mode. -/
def Sem.longModeStack (offset : Nat) (external : Bool) : Sem (Bits 64) := do
  let outside := Exception.invalidTss ⟨.segment (← regs).tr.selector, external⟩
  (← longModeTask external).read 64 offset outside

/-- Load the stack for the current level. -/
def Sem.switchStack (external : Bool) : Sem Unit :=
  onFault Tss.enterStack fun e => raise (e.withExternal external)

end X86

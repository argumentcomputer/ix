-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Sem.Breakpoint

/-! Fences and cache control. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The translation a store would make, without its faults. -/
def touchForWrite (a : Address) : Sem Unit := void (toOption (locateMem a 1 .write))

/-- A byte load's checks and breakpoints, but execute-only code passes in CS, and may pass in
another segment register, where only a host can put it. -/
def checkLine (a : Address) : Sem Unit := do
  let r ← regs
  let s := r.segment a.seg
  let code := a.seg == .cs || (← anyBoolIf (!r.in64BitMode && s.isCode && !s.readable))
  let la ← linearAddress a.seg (← effectiveAddress a) 1 (if code then .execute else .read)
  checkLass a.seg la 1 .read
  void (translateLinear la .read)
  watchAsRead la

/-- A page fault names the start of the line, or the addressed byte under `clzeroFaultsInLine`. -/
def execClzero (seg : Seg) (offset : Bits 64) : Sem Unit := do
  let la ← linearAddress seg offset 1 .write
  let inLine := la &&& 63#64
  whenShownIf .clzeroFaultsInLine (inLine != 0#64) (void (locate seg offset 1 .write))
  let whole := void (linearAddress seg ((← regs).addressWidth.wrap (offset - inLine)) 64 .write)
  if (← regs).in64BitMode then maybe whole else whole
  storeAs .nonTemporal .nonTemporal (← locatePages (la - inLine) 64 .write) 0#512

/-- An MFENCE that serializes, as AMD's does, need not wait for a write through CR8. -/
def CacheInstr.run : CacheInstr → Sem Unit
  | .sfence => fence (.buffered .sfence)
  | .lfence => fence .lfence
  | .mfence => do
    if ← shows .mfenceOrdersDataOnly then fence (.buffered .mfence) else do
      fence .drain
      discardPrefetch
  | .serialize => Sem.serialize
  | .mcommit => ud
  | .pause => pure ()
  | .prefetch .w a => do
    whenShownIf .prefetchwMarks (← quirk .prefetchSetsDirty) (touchForWrite a)
  | .prefetch _ _ | .cldemote _ => pure ()
  | .clflush a => do
    checkLine a
    unlessShown .clflushOrdersNothing (fence (.buffered .sfence))
  | .clflushopt a | .clwb a => checkLine a
  | .clzero seg addressSize => do execClzero seg (Bits.zext 64 (← readGpr addressSize.size .rax))

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits
public import X86.Base.Table

/-! Flexible return and event delivery (FRED) enters a 64-bit kernel without the interrupt
descriptor table. The kernel has four stack levels and sets the least level for each event. SDM 3A
8.2. -/

@[expose] public section
namespace X86

abbrev StackLevel := Bits 2

structure FredConfig where
  /-- The stack in use. -/
  level : StackLevel
  /-- A delivery that stays on the current stack skips one shadow-stack slot. -/
  skipsSlot : Bool
  /-- It also skips this many 64-byte lines of the stack. -/
  skippedLines : Bits 3
  /-- For external interrupts of kernel code. -/
  interruptLevel : StackLevel
  handlerPage : Bits 52

def FredConfig.toBits (c : FredConfig) : Bits 64 :=
  c.handlerPage ++ 0#1 ++ c.interruptLevel ++ c.skippedLines ++ 0#2 ++
    Bits.ofBool 1 c.skipsSlot ++ 0#1 ++ c.level

def FredConfig.ofBits (x : Bits 64) : FredConfig :=
  { level := x.slice 0 2, skipsSlot := x.bit 3, skippedLines := x.slice 6 3
    interruptLevel := x.slice 9 2, handlerPage := x.slice 12 52 }

structure Fred where
  config : FredConfig
  /-- A stack level for each of the first 32 vectors. -/
  stklvls : Bits 64
  rsp : Table StackLevel (Bits 64)
  /-- For stack levels 1 to 3. Level 0 uses the one saved for privilege level 0. -/
  (ssp1 ssp2 ssp3 : Bits 64)

def Fred.initial : Fred := ⟨.ofBits 0#64, 0#64, .const 0#64, 0#64, 0#64, 0#64⟩

def Fred.atLevel (f : Fred) (level : StackLevel) : Fred :=
  { f with config.level := level }

end X86

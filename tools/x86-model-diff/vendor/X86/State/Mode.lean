-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs

/-! The mode of a processor, and other facts read from its registers. -/

@[expose] public section
namespace X86

/-! ## Modes -/

/-- `compat16` and `compat32` are in long mode. `wideV86` is 32-bit code in virtual-8086 mode. -/
inductive Mode
  | real16 | real32 | v86 | wideV86 | protected16 | protected32 | compat16 | compat32 | long64
  deriving DecidableEq

def Mode.is64Bit (m : Mode) : Bool := m == .long64

def Mode.codeSize : Mode → Size16Up
  | .long64 => .b64
  | .real32 | .wideV86 | .protected32 | .compat32 => .b32
  | .real16 | .v86 | .protected16 | .compat16 => .b16

/-- How many of the first 16 vector registers the mode can name. -/
def Mode.lowVectors (m : Mode) : Nat := if m.is64Bit then 16 else 8

def Mode.hasVex : Mode → Bool
  | .real16 | .real32 | .v86 | .wideV86 => false
  | _ => true

/-- Outside long mode the 64-bit flag is ignored, so the 32-bit flag alone gives the size. -/
def CodeSize.mode (longModeActive : Bool) : CodeSize → Mode
  | .code16 => if longModeActive then .compat16 else .protected16
  | .code32 => if longModeActive then .compat32 else .protected32
  | .code64 => if longModeActive then .long64 else .protected16
  | .reserved => if longModeActive then .long64 else .protected32

/-- Real mode ignores the 64-bit flag. -/
def CodeSize.realMode : CodeSize → Mode
  | .code16 | .code64 => .real16
  | .code32 | .reserved => .real32

/-- Only VMRUN starts 32-bit code in virtual-8086 mode. APM 2 15.5.1. -/
def CodeSize.v86Mode : CodeSize → Mode
  | .code16 | .code64 => .v86
  | .code32 | .reserved => .wideV86

def Regs.mode (r : Regs) : Mode :=
  if !r.cr0.pe then r.cs.codeSize.realMode
  else if r.systemFlags.vm && !r.efer.lma then r.cs.codeSize.v86Mode
  else r.cs.codeSize.mode r.efer.lma

/-- The bits that select the mode agree, as they do when a processor starts an instruction. An
SVM guest may page in real mode (APM 2 15.19). -/
def Regs.consistent (r : Regs) : Bool :=
  r.efer.lma == (r.efer.lme && r.cr0.pg) &&
    (if r.efer.lma then r.cr4.pae else !r.cr4.pcide) &&
    (r.cr0.pe || ((!r.cr0.pg || r.virt.inSvmGuest) && r.cpl == ring0)) &&
    (!r.systemFlags.vm || (!r.efer.lma && r.cpl == ring3))

def Regs.in64BitMode (r : Regs) : Bool := r.mode.is64Bit

def Regs.inRealMode (r : Regs) : Bool := !r.cr0.pe

def Regs.inV86Mode (r : Regs) : Bool := r.mode == .v86 || r.mode == .wideV86

/-- The two modes in which selectors are addresses. -/
def Regs.in8086Mode (r : Regs) : Bool := r.inRealMode || r.inV86Mode

/-! ## Privilege -/

def Regs.inUserMode (r : Regs) : Bool := r.cpl == ring3

def Regs.ioPrivileged (r : Regs) : Bool := Bits.ule r.cpl r.systemFlags.iopl

/-- Whether the program is kept from the real interrupt flag. -/
def Regs.ioplSensitive (r : Regs) : Bool := r.inV86Mode && !r.ioPrivileged

/-- Whether VIF can stand in for IF. SDM 3B 23.3.2 and 23.4, APM 2 8.10. -/
def Regs.virtualInterrupts (r : Regs) : Bool :=
  if r.inV86Mode then r.cr4.vme else r.cr4.pvi && r.inUserMode

/-- The flags as PUSHF shows them. -/
def Regs.pushfImage (r : Regs) : Bits 64 :=
  let f := { r.systemFlags with vm := false, rf := false }
  r.flags.toBits ||| (if r.ioplSensitive then { f with ie := f.vif, iopl := ring3 } else f).toBits

/-- A code segment of a size that can run: not `reserved` in long mode, and 64-bit for the kernel
with FRED. SDM 3A 8.5.2. -/
def Segment.runnable (d : Segment) (r : Regs) : Bool :=
  d.isCode && !(r.efer.lma && d.codeSize == .reserved) &&
    (!r.cr4.fred || r.inUserMode || d.codeSize == .code64)

/-! ## Addresses -/

/-- The width of linear addresses and of the registers that hold them. -/
def Regs.addressWidth (r : Regs) : Size32Up := if r.in64BitMode then .b64 else .b32

/-- The width of the addresses of system tables. -/
def Regs.systemWidth (r : Regs) : Size32Up := if r.efer.lma then .b64 else .b32

abbrev Regs.paging (r : Regs) : Paging :=
  { cr0 := r.cr0, cr3 := r.cr3, cr4 := r.cr4, efer := r.efer
    pat := r.pat, pkru := r.pkru, pkrs := r.pkrs
    inGuest := r.virt.inGuest, guest := r.virt.space }

/-- The lowest bit of the tag in a data address. A tag ends at bit 62, so 63 means there is none.
SDM 3A 4.4. -/
def Regs.tagStart (r : Regs) (la : Bits 64) : Nat :=
  if la.msb then (if r.cr4.lamSup then r.cr4.linearBits else 63)
  else if r.cr3.lamU57 then 57 else if r.cr3.lamU48 then 48 else 63

def Regs.ignoresTags (r : Regs) : Bool :=
  r.cr4.lamSup || r.cr3.lamU57 || r.cr3.lamU48 || r.efer.uaie

/-! ## Control-flow enforcement -/

def Regs.cetControl (r : Regs) : CetControl := if r.inUserMode then r.cet.user else r.cet.kernel

def Regs.shadowEnabled (r : Regs) : Bool := r.cr4.cet && r.cetControl.shStkEn

def Regs.shadowActive (r : Regs) : Bool := r.shadowEnabled && !r.in8086Mode

/-- Outside 64-bit mode the shadow stack must lie below 4 GB. -/
def Regs.sspTooHigh (r : Regs) : Bool := r.shadowActive && r.addressWidth.wrap r.ssp != r.ssp

def Regs.tracking (r : Regs) : Bool := r.cr4.cet && r.cetControl.endbrEn && !r.in8086Mode

def Regs.awaitsEndbranch (r : Regs) : Bool := r.tracking && r.cetControl.tracker == .waiting

def Regs.withTracker (r : Regs) (t : Tracker) : Regs :=
  let e := { r.cetControl with tracker := t }
  { r with cet := if r.inUserMode then { r.cet with user := e } else { r.cet with kernel := e } }

/-- Virtual-8086 mode cannot be entered while this holds. -/
def Regs.userCetEnabled (r : Regs) : Bool :=
  r.cr4.cet && (r.cet.user.shStkEn || r.cet.user.endbrEn)

/-! ## Debug traps -/

/-- TF asks for a trap after every instruction, not only after branches. -/
def Regs.stepsInstructions (r : Regs) : Bool := r.systemFlags.tf && !r.debug.debugCtl.btf

/-- A debug trap is due, or perhaps due. -/
def Regs.trapPending (r : Regs) : Bool := r.breakpointDue != .no || r.busLockDue

/-- A debug trap is surely due, so interrupts wait. -/
def Regs.trapDue (r : Regs) : Bool :=
  r.breakpointDue.hits &&& r.debug.dr7.enabled != 0#4 || r.breakpointDue == .unnamed
    || r.busLockDue

/-- Breakpoints are enabled, but GIF turns them off. APM 2 15.17. -/
def Regs.mutesBreakpoints (r : Regs) : Bool := !r.virt.gif && r.debug.dr7.enables != 0#8

/-! ## Hosts and guests -/

/-- Not a guest, nor kernel code that has turned on virtual machines, and breakpoints act as
usual. -/
def Regs.runsPlainly (r : Regs) : Bool :=
  let off := r.virt.isBare && r.virt.gif && !r.cr4.vmxe && !r.efer.svme
  (off || (!r.virt.inGuest && r.cpl != ring0)) && !r.mutesBreakpoints

end X86

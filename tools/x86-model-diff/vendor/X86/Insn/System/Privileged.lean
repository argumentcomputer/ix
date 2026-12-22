-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.ControlReg
public import X86.Insn.System.DebugReg
public import X86.Insn.System.FredReturn
public import X86.Insn.System.Invalidate
public import X86.Insn.System.KernelEntry
public import X86.Insn.System.MsrList
public import X86.Syntax.System

/-! The instructions a kernel uses to set up protection, paging and interrupts. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A 16-bit operand size leaves 24 bits of the base. -/
def readTableRegister (size : Size16Up) (a : Address) : Sem TableRegister := do
  let width := if size == .b64 then Size.b64 else .b32
  let (limit, address) ←
    loadInTurn .systemChecksReorder (readMem .b16 a) (readMem width (a.plus 2))
  let base := Bits.zext 64 (address.slice 0 (max 24 size.bits))
  gpIf (!(← cpu).canonical base)
  pure ⟨base, limit⟩

/-- A local table or task segment, described in the global table, by two entries in 64-bit mode.
APM 2 4.8.3. -/
def readSystemSegment (s : Selector) (type : Bits 5) : Sem (SystemSegment × Size16To32) := do
  let code : ErrorCode := ⟨.segment s, false⟩
  let lowerHalf := fun (wide : Bool) => do
    whenQuirkIf .ltrReadsBothFirst (wide && type != Descriptor.localTable) do
      maybe (void (readDescriptor s 0 false))
      void (readDescriptor s 1 false)
    let lower ← readDescriptor s 0 false
    raiseIf (!lower.hasType (← regs) type) (.generalProtection code)
    raiseIf (!lower.present) (.segmentNotPresent code)
    pure lower
  let upperHalf : Sem Descriptor := do
    let upper ← readDescriptor s 1 false
    raiseIf (upper.type != 0#5 || !(← cpu).canonical (upper.bits <<< 32)) (.generalProtection code)
    pure upper
  raiseIf s.isLocal (.generalProtection code)
  let r ← regs
  let wide ← if r.in64BitMode then pure true else showsIf .lldtLtrReadTwoEntries r.efer.lma
  let (lower, upper) ←
    inTurn .systemChecksReorder (lowerHalf wide) (if wide then upperHalf else pure ⟨0#64⟩)
  let table : SystemTable := ⟨(upper.bits <<< 32) ||| (lower.segment s).base, lower.limit⟩
  pure (⟨s, table, lower.bits.slice 40 16⟩, lower.systemSize)

def execLldt (s : Selector) : Sem Unit := do
  let x ← if s.isNull then pure (.empty s)
    else do pure (← readSystemSegment s Descriptor.localTable).1
  modifyRegs fun r => { r with ldtr := x }

/-- Marks the task busy. A first attempt may leave the mark as it is and read again. -/
def execLtr (s : Selector) : Sem Unit := do
  let read := readSystemSegment s Descriptor.availableTask
  whenShown .systemChecksReorder do
    void read
    void (markType s false 1 true 0#64 fun _ => true)
  let (segment, size) ← read
  markTaskBusy s
  modifyRegs fun r => { r with tr := ⟨segment, size⟩ }

/-- The SDM both exempts conforming code from the privilege check and does not. -/
def execLkgs (s : Selector) : Sem Unit := do
  let strict ← anyBool
  let valid := fun (d : Segment) =>
    d.readable && (Bits.ule s.rpl d.dpl || (d.conforming && !strict))
  let x ← if s.isNull then pure (Segment.null s.rpl)
    else loadSegment s false valid .segmentNotPresent
  modifyRegs fun r => { r with gs := { x with base := r.gs.base }, kernelGsBase := x.base }

/-- With EFER.INTWB an interrupt may stop the instruction. That differs from one taken before it
only in RF and in a delay after STI or a load of SS, so it restarts only to change those.
APM 3 WBINVD. -/
def execWbinvd : Sem Unit := do
  serialize
  let start ← startRegs
  let delayed := start.interruptShadow != .none
  when (start.efer.intwb && (delayed || !start.systemFlags.rf)) (maybe do
    let resume := !delayed || (← anyBool)
    modifyRegs fun r =>
      { r with rip := start.rip, systemFlags.rf := resume })

def readWord (a : Address) (offset : Nat) : Sem (Bits 64) := do
  load 64 (← locateRun a offset 8 .read)

/-- A register at the width of the mode. -/
def readNative (g : Gpr) : Sem (Bits 64) := do return (← regs).addressWidth.wrap (← gpr g)

/-- The value that MOV writes to a control register. -/
def movedToCr (src : Gpr) : ControlReg → Sem (Bits 64)
  | .cr3 => do
    let whole := (← regs).cr4.pcide && (← quirk .narrowCr3MoveKeeps)
    pure ((← readNative src) ||| (← gpr src) &&& Bits.ofFlags 64 [(63, whole)])
  | _ => readNative src

def writeNative (g : Gpr) (v : Bits 64) : Sem Unit := do setGpr g ((← regs).addressWidth.wrap v)

def implicitAddress (size : Size16Up) : Sem (Bits 64) := do
  pure (Bits.zext 64 (← readGpr size.size .rax))

/-- How instructions reach control registers and MSRs. A host may stand in between. -/
structure SystemAccess where
  readCr : ControlReg → Sem (Bits 64)
  writeCr : ControlReg → Bits 64 → Sem Unit
  /-- CLTS, or LMSW with its operand. -/
  changeCr0 : (Cr0 → Cr0) → (operand : Bits 16) → Sem Unit
  readMsr : Bits 32 → Sem (Bits 64)
  writeMsr : Bits 32 → Bits 64 → Sem Unit

def SystemAccess.direct : SystemAccess where
  readCr cr := cr.shown
  writeCr cr v := cr.write v
  changeCr0 f _ := modifyRegs fun r => { r with cr0 := f r.cr0 }
  readMsr index := (Msr.ofIndex index).read
  writeMsr index := (Msr.ofIndex index).write

def debugMoveRaisesUd (dr : Bits 3) : Sem Bool := do
  let invalid := DebugReg.isAlias dr && (← regs).cr4.de
  let early := !invalid && (← quirk .gdBeforePrivilege)
  when (← usually .systemChecksReorder early) DebugReg.checkGuard
  pure invalid

/-- Whether the instruction is invalid in this state, which is mostly checked before privilege. -/
def Privileged.raisesUd : Privileged → Sem Bool
  | .movToDr dr _ | .movFromDr _ dr => debugMoveRaisesUd dr
  | .clac | .stac | .lkgs _ => do return (← regs).cpl != ring0
  | .lldt _ | .ltr _ | .invlpgb _ | .tlbsync => do return (← regs).in8086Mode
  | .invlpga _ => do
    mayRequireCpl0
    checkHiddenSvm
    pure ((← regs).in8086Mode || !(← regs).efer.svme)
  | .erets | .eretu => do return !(← regs).cr4.fred || (← regs).cpl != ring0
  | .swapgs => do return (← regs).cr4.fred
  | .sysret _ => do return !(← regs).efer.sce || (← regs).cr4.fred
  | .sysexit _ => do
    mayRequireCpl0
    pure ((← regs).cr4.fred || ((← regs).efer.lma && (← quirk .sysenterLegacyOnly)))
  | .hlt | .movToCr _ _ | .movFromCr _ _ | .lmsw _ | .clts | .lgdt _ _ | .lidt _ _
  | .rdmsr | .wrmsr | .wrmsrns | .rdmsrlist | .wrmsrlist | .rdmsrImm _ _ | .wrmsrnsImm _ _
  | .invlpg _ | .invpcid _ _ | .invd | .wbinvd | .wbnoinvd | .repneWbinvd | .hreset => pure false

def Privileged.execWith (via : SystemAccess) : Privileged → Sem Unit
  | .sysret size => execSysret size
  | .sysexit size => execSysexit size
  | .erets => execErets
  | .eretu => execEretu
  | .swapgs => swapGs
  | .clac => setSystemFlags fun f => { f with ac := false }
  | .stac => setSystemFlags fun f => { f with ac := true }
  | .hlt => do  -- a trap held by a load of SS need not prevent the halt
    when ((← regs).breakpointDue != .no) (maybe (modifyRegs (setDue .perhaps)))
    unlessTrapped (shows .steppedHaltStops) halt
  | .movToCr cr src => do
    via.writeCr cr (← movedToCr src cr)
    ControlReg.clobberFlags src
  | .movFromCr dst cr => do
    writeNative dst (← via.readCr cr)
    ControlReg.clobberFlags dst
  | .movToDr dr src => do
    (← DebugReg.named dr).write (← readNative src)
    ControlReg.clobberFlags src
  | .movFromDr dst dr => do
    writeNative dst ((← DebugReg.named dr).read (← regs).debug)
    ControlReg.clobberFlags dst
  | .lmsw src => do
    let v ← src.read
    -- LMSW can set PE but not clear it.
    via.changeCr0
      (fun x => { x with pe := x.pe || v.bit 0, mp := v.bit 1, em := v.bit 2, ts := v.bit 3 }) v
    unlessShown .lmswKeepsBuffer serialize
  | .clts => via.changeCr0 (fun x => { x with ts := false }) 0#16
  | .rdmsr => do writeEdxEax (← via.readMsr (← readGpr .b32 .rcx))
  | .wrmsr => do
    let index ← readGpr .b32 .rcx
    via.writeMsr index (← readEdxEax)
    (Msr.ofIndex index).spec.afterWrite
  | .wrmsrns => do via.writeMsr (← readGpr .b32 .rcx) (← readEdxEax)
  | .rdmsrlist => MsrList.run (MsrList.save via.readMsr)
  | .wrmsrlist => MsrList.run (MsrList.restore via.writeMsr)
  | .rdmsrImm dst index => do setGpr dst (← via.readMsr index)
  | .wrmsrnsImm index src => do via.writeMsr index (← gpr src)
  | .lgdt size a => do
    let table ← readTableRegister size a
    modifyRegs fun r => { r with gdtr := table }
    serialize
  | .lidt size a => do
    let table ← readTableRegister size a
    modifyRegs fun r => { r with idtr := table }
    serialize
  | .lldt selector => do
    execLldt (.ofBits (← selector.read))
    serialize
  | .ltr selector => do
    execLtr (.ofBits (← selector.read))
    serialize
  | .lkgs selector => do execLkgs (.ofBits (← selector.read))
  | .invlpg a => execInvlpg a
  | .invlpga size => do execInvlpga (← readGpr .b32 .rcx) (← implicitAddress size)
  | .invlpgb size => do
    Invlpgb.run ⟨← implicitAddress size, ← readGpr .b32 .rcx, ← readGpr .b32 .rdx⟩ size.size
  | .tlbsync => do
    gpIf ((← regs).efer.enhancedTlbi && (← readNative .rax) >>> 1 != 0#64)
    serialize
    -- It runs again while a shootdown that this processor asked for is pending.
    when (← askPlatform .tlbsync) do
      setResumeFlag
      restart
  | .invpcid kind a => do
    let k ← readNative kind
    let (_, context, la) ← inTurn .systemChecksReorder (gpIf (k >>> 2 != 0#64))
      (inTurn .systemChecksReorder (readWord a 0) (readWord a 8))
    execInvpcid k context la
  -- INVD discards modified cache lines, and the model has no data caches.
  | .invd => stuck .memory
  | .wbinvd | .wbnoinvd | .repneWbinvd => execWbinvd
  | .hreset => do
    let enabled := (← PlatformMsr.setting IntelMsr.hresetEnable).getD 0#64
    gpIf (!Bits.subsetOf (Bits.zext 64 (← readGpr .b32 .rax)) enabled)

/-- The faults for mode and privilege. -/
def Privileged.require (i : Privileged) : Sem Unit := do
  udIf (← i.raisesUd)
  requireCpl0

def Privileged.runWith (i : Privileged) (via : SystemAccess) : Sem Unit := do
  i.require
  i.execWith via

def Privileged.run (i : Privileged) : Sem Unit := i.runWith .direct

end X86.Insn

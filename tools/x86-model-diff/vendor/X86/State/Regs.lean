-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.State.Cet
public import X86.State.Debug
public import X86.State.Fred
public import X86.State.Paging
public import X86.State.X87
public import X86.State.Tiles
public import X86.State.Uintr
public import X86.State.Segment
public import X86.Base.Size
public import X86.State.Virt
public import X86.Base.Table

/-! The registers of one logical processor. -/

@[expose] public section
namespace X86

inductive Gpr
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  deriving DecidableEq, Hashable

def Gpr.ofBits (x : Bits 5) : Gpr :=
  List.getD
    [rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15,
     r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]
    x.toNat rax

def Gpr.ofNumber (n : Nat) : Gpr := ofBits (Bits.ofNat 5 n)

def Gpr.number : Gpr → Nat
  | .rax => 0
  | .rcx => 1
  | .rdx => 2
  | .rbx => 3
  | .rsp => 4
  | .rbp => 5
  | .rsi => 6
  | .rdi => 7
  | .r8 => 8
  | .r9 => 9
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15
  | .r16 => 16
  | .r17 => 17
  | .r18 => 18
  | .r19 => 19
  | .r20 => 20
  | .r21 => 21
  | .r22 => 22
  | .r23 => 23
  | .r24 => 24
  | .r25 => 25
  | .r26 => 26
  | .r27 => 27
  | .r28 => 28
  | .r29 => 29
  | .r30 => 30
  | .r31 => 31

/-- A vector register number. -/
abbrev VReg := Bits 5

/-- A mask register. -/
structure KReg where
  number : Bits 3
  deriving DecidableEq, Hashable

/-- An MMX register: the low 64 bits of the x87 register with the same physical number. -/
structure MReg where
  number : Bits 3

inductive Seg
  | es | cs | ss | ds | fs | gs
  deriving DecidableEq

def Seg.all : List Seg := [es, cs, ss, ds, fs, gs]

def Seg.number (s : Seg) : Nat := all.idxOf s

/-- The registers that instructions change at every privilege level. SDM 1 3.2. -/
structure UserRegs where
  gpr : Table Gpr (Bits 64)
  rip : Bits 64
  flags : Flags
  /-- The rest of RFLAGS, of which user code can change only some bits. -/
  systemFlags : SystemFlags
  /-- The six segments. 64-bit code uses just the bases of FS and GS, for thread-local storage. -/
  (es cs ss ds fs gs : Segment)
  vec : Table VReg (Bits 512)
  mask : Table KReg (Bits 64)
  x87 : X87
  mxcsr : Mxcsr
  tiles : Tiles
  /-- Rights that user code can withdraw from groups of pages. -/
  pkru : Bits 32
  /-- The top of the shadow stack. -/
  ssp : Bits 64

/-- The kernel's registers. User code changes them only by changing level, switching tasks
or taking an interrupt, except for the tracker in `cet` and the enable flag in `uintr`. -/
structure SystemRegs where
  /-- The local descriptor table and the task-state segment. -/
  ldtr : SystemSegment
  tr : Tss
  /-- The global descriptor table and the interrupt descriptor table. -/
  gdtr : TableRegister
  idtr : TableRegister
  /-- The privilege level: 0 is the kernel, 3 is user code. -/
  cpl : Bits 2
  cr0 : Cr0
  /-- Where the most recent page fault struck. -/
  cr2 : Bits 64
  cr3 : Cr3
  cr4 : Cr4
  /-- Interrupts whose priority class is this or lower wait. -/
  cr8 : Bits 4
  xcr0 : Xcr0
  /-- The kernel's own state components that XSAVES may save. -/
  xss : Bits 64
  /-- State components whose use faults, and those behind the last such fault. SDM 1 13.14. -/
  (xfd xfdErr : Bits 64)
  efer : Efer
  debug : Debug
  /-- The selectors that SYSCALL and SYSRET load. -/
  star : Star
  /-- The entry points of SYSCALL from 64-bit and from 32-bit code. -/
  lstar : Bits 64
  cstar : Bits 64
  /-- The flags that SYSCALL clears. -/
  fmask : Bits 64
  /-- The base that SWAPGS exchanges with that of GS. -/
  kernelGsBase : Bits 64
  sysenter : Sysenter
  /-- A number the kernel gives this processor, which user code can read. -/
  tscAux : Bits 32
  /-- What the time-stamp counter adds to the processor's clock. -/
  tscAdjust : Bits 64
  /-- The table of memory types that page entries index. -/
  pat : Bits 64
  /-- As `pkru`, for the kernel's pages. -/
  pkrs : Bits 32
  /-- The name of the running process in commands to devices; bit 31 says that it is valid. -/
  pasid : Bits 64
  /-- The address of the bitmap that grants MSRs to user code; bit 0 enables it. -/
  userMsrCtl : Bits 64
  cet : Cet
  fred : Fred
  uintr : Uintr
  virt : Virt

/-- The instruction that holds back interrupts until the next one completes. SDM 2 STI and MOV. -/
inductive InterruptShadow
  | none | sti | movSs
  deriving DecidableEq

/-- A copy of the registers that XSAVE manages. Of `gpr`, only R16 to R31 count. SDM 1 13.5,
APX 3.1.4.3.3. -/
structure XsaveState where
  gpr : Table Gpr (Bits 64)
  vec : Table VReg (Bits 512)
  mask : Table KReg (Bits 64)
  x87 : X87
  mxcsr : Mxcsr
  tiles : Tiles
  pkru : Bits 32
  pasid : Bits 64
  cet : Cet
  uintr : Uintr

/-- What the processor remembers of the last XRSTOR or XRSTORS. SDM 1 13.6. -/
structure XrstorInfo where
  /-- Who ran it. -/
  cpl : Bits 2
  inGuest : Bool
  address : Bits 64
  /-- The layout word of the area, and the components that a save to it may skip. The upper half of
  `components` lists them for code outside 64-bit mode, which saves fewer registers. -/
  (xcompBv components : Bits 64)
  result : XsaveState

/-- The classes of interrupt that decide what a fault during a delivery turns into. -/
inductive ExceptionClass
  | benign | contributory | pageFault | doubleFault
  deriving DecidableEq

/-- What the processor remembers outside the registers that instructions name. -/
structure HiddenRegs where
  interruptShadow : InterruptShadow
  /-- NMIs wait until the handler of the last one returns. -/
  nmiBlocked : Bool
  /-- A debug trap is owed for a breakpoint. -/
  breakpointDue : PendingBreakpoint
  /-- A debug trap is owed for a bus lock. -/
  busLockDue : Bool
  /-- The class of the interrupt being delivered, until its delivery ends. -/
  delivering : Option ExceptionClass
  xrstorInfo : Option XrstorInfo
  /-- The line of memory that MONITOR watches, or nothing. -/
  monitored : Loc

def HiddenRegs.initial : HiddenRegs :=
  { interruptShadow := .none, nmiBlocked := false, breakpointDue := .no, busLockDue := false
    delivering := none, xrstorInfo := none, monitored := [] }

/-- The state an instruction computes on. A fault restores it. -/
structure Regs extends user : UserRegs, system : SystemRegs, hidden : HiddenRegs

def Regs.rflags (r : Regs) : Bits 64 := r.flags.toBits ||| r.systemFlags.toBits

/-- The time-stamp counter when the clock shows `time`. SDM 3B 20.17.3. -/
def Regs.timeStamp (r : Regs) (time : Nat) : Bits 64 := Bits.ofNat 64 time + r.tscAdjust

/-- What a deadline is compared with: the counter, which may wrap, until the clock outgrows 64
bits. From then on every deadline is past, so none is missed forever. -/
def Regs.timerTime (r : Regs) (time : Nat) : Nat :=
  if time <ᵇ 2 ^ 64 then (r.timeStamp time).toNat else time

def Regs.pasidValid (r : Regs) : Bool := r.pasid.bit 31

def Regs.userMsrsEnabled (r : Regs) : Bool := r.userMsrCtl.bit 0

def Regs.segment (r : Regs) : Seg → Segment
  | .es => r.es
  | .cs => r.cs
  | .ss => r.ss
  | .ds => r.ds
  | .fs => r.fs
  | .gs => r.gs

def Regs.setSegment (r : Regs) : Seg → Segment → Regs
  | .es, x => { r with es := x }
  | .cs, x => { r with cs := x }
  | .ss, x => { r with ss := x }
  | .ds, x => { r with ds := x }
  | .fs, x => { r with fs := x }
  | .gs, x => { r with gs := x }

def Regs.xsaveState (r : Regs) : XsaveState :=
  ⟨r.gpr, r.vec, r.mask, r.x87, r.mxcsr, r.tiles, r.pkru, r.pasid, r.cet, r.uintr⟩

def Regs.withXsaveState (r : Regs) (m : XsaveState) : Regs :=
  { r with gpr := m.gpr, vec := m.vec, mask := m.mask, x87 := m.x87, mxcsr := m.mxcsr
           tiles := m.tiles, pkru := m.pkru, pasid := m.pasid, cet := m.cet, uintr := m.uintr }

end X86

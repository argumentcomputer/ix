-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ControlFlow
public import X86.Syntax.Operand
public import X86.Sem.Registers

/-! The meaning of integer operands: reading, writing and updating them. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {sz : Size}

/-! ## Addresses -/

def AddrOrigin.value (r : Regs) : AddrOrigin → Bits 64
  | .rip => r.rip
  | .regs base index =>
    (base.map r.gpr.get).getD 0#64 +
      (index.map fun i => r.gpr.get i.reg <<< i.scale.shift).getD 0#64

abbrev Address.width (a : Address) : Nat := a.addressSize.bits

/-- The address in a register, as some instructions imply it. -/
abbrev Address.inReg (seg : Seg) (base : Gpr) (addressSize : Size16Up) : Address :=
  ⟨seg, .regs (some base) none, 0#64, addressSize⟩

def Address.plus (a : Address) (bytes : Nat) : Address :=
  { a with disp := a.disp + Bits.ofNat 64 bytes }

/-- The offset in the segment. -/
def effectiveAddress (a : Address) : Sem (Bits 64) := do
  pure (Bits.zext 64 (Bits.zext a.width (a.origin.value (← regs) + a.disp)))

/-- The linear address of an operand, before any check. -/
def linearStart (a : Address) : Sem (Bits 64) := do
  pure (Segmentation.start (← regs) a.seg (← effectiveAddress a))

/-! ## Registers -/

def LoadableSeg.seg : LoadableSeg → Seg
  | .es => .es
  | .ss => .ss
  | .ds => .ds
  | .fs => .fs
  | .gs => .gs

def HighByte.gpr : HighByte → Gpr
  | .ah => .rax
  | .ch => .rcx
  | .dh => .rdx
  | .bh => .rbx

def readGpr (sz : Size) (g : Gpr) : Sem (Bits sz.bits) := do return Bits.zext sz.bits (← gpr g)

/-- A 32-bit write clears the upper half; narrower writes keep the other bits. -/
def writeGpr (sz : Size) (g : Gpr) (v : Bits sz.bits) : Sem Unit := do
  let old ← gpr g
  setGpr g (if sz.bits <ᵇ 32 then Bits.splice old 0 v else Bits.zext 64 v)

def writeGprZx {n : Nat} (g : Gpr) (v : Bits n) : Sem Unit := setGpr g (Bits.zext 64 v)

def Ndd.left : Ndd Gpr Gpr → Gpr
  | .inPlace r => r
  | .into _ r => r

def Ndd.write (sz : Size) (v : Bits sz.bits) : Ndd Gpr Gpr → Sem Unit
  | .inPlace r => writeGpr sz r v
  | .into r _ => writeGprZx r v

def readGprPair (sz : Size) (high low : Gpr) : Sem (Bits (sz.bits + sz.bits)) := do
  pure ((← readGpr sz high) ++ (← readGpr sz low))

/-- The high half wins if the registers are the same. -/
def writeGprPair {n : Nat} (sz : Size) (high low : Gpr) (x : Bits n) : Sem Unit := do
  writeGpr sz low (Bits.slice x 0 sz.bits)
  writeGpr sz high (Bits.slice x sz.bits sz.bits)

def readEdxEax : Sem (Bits 64) := readGprPair .b32 .rdx .rax

def writeEdxEax (v : Bits 64) : Sem Unit := writeGprPair .b32 .rdx .rax v

def readReg : {sz : Size} → Reg sz → Sem (Bits sz.bits)
  | sz, .low g => readGpr sz g
  | _, .high r => do return Bits.slice (← gpr r.gpr) 8 8

def writeReg : {sz : Size} → Reg sz → Bits sz.bits → Sem Unit
  | sz, .low g, v => writeGpr sz g v
  | _, .high r, v => do setGpr r.gpr (Bits.splice (← gpr r.gpr) 8 v)

/-! ## Memory -/

def locateMem (a : Address) (bytes : Nat) (kind : AccessKind) : Sem Loc := do
  locate a.seg (← effectiveAddress a) bytes kind

def readMem (sz : Size) (a : Address) : Sem (Bits sz.bits) := do
  load sz.bits (← locateMem a sz.bytes .read)

abbrev writeMem (sz : Size) (a : Address) (v : Bits sz.bits) : Sem Unit := do
  store (← locateMem a sz.bytes .write) v

/-- An operand of any width, whose pieces may be translated one by one. -/
abbrev readWide (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
  loadAt atomicity a.seg (← effectiveAddress a) n

abbrev writeWide {n : Nat} (atomicity : Atomicity) (kind : StoreKind) (a : Address) (v : Bits n) :
    Sem Unit := do
  storeAt atomicity kind a.seg (← effectiveAddress a) v

/-- The linear address of part of an operand that is exempt from alignment checking. -/
def linearPart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem (Bits 64) := do
  linearAddress a.seg ((← effectiveAddress a) + Bits.ofNat 64 offset) bytes kind

def locateRun (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc := do
  if bytes == 0 then pure [] else do locatePages (← linearPart a offset bytes kind) bytes kind

/-- How many of the first `bytes` of an operand lie past the end of a 16-bit or 32-bit address
range. -/
def overhang (a : Address) (bytes : Nat) : Sem Nat := do
  if a.addressSize == .b64 then pure 0
  else do pure ((← effectiveAddress a).toNat + bytes - 2 ^ a.width)

/-- Part of an operand that processors access in pieces, each with its own address. A part wholly
past the end of the address range starts again at offset zero if it `wraps`. Under `wrapFree` any
number of the last bytes past the end may wrap. -/
def locateWrapping (wraps : Bool) (a : Address) (offset bytes : Nat) (kind : AccessKind) :
    Sem Loc := do
  let beyond := min bytes (← overhang a (offset + bytes))
  let wrapped ← if ← usuallyIf .wrapFree wraps (beyond == bytes) then pure bytes
    else do if ← showsIf .wrapFree (beyond != 0) then anyUpTo beyond else pure 0
  let head := locateRun a offset (bytes - wrapped) kind
  if wrapped == 0 then head else do
    let (first, rest) ← par head (locateRun (a.plus (offset + bytes - wrapped)) 0 wrapped kind)
    pure (first ++ rest)

def locatePart (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc :=
  locateWrapping true a offset bytes kind

/-- Two translations, in order except under `laterFaultFirst`. -/
def locateBoth {α β : Type} (x : Sem α) (y : Sem β) : Sem (α × β) :=
  parUnder .laterFaultFirst x y

/-- One operand stored as two accesses, neither promised to be atomic. If `careful`, both are
checked first. -/
def storeInTwo {m n : Nat} (careful : Bool) (a : Address) (low : Bits m) (high : Bits n) :
    Sem Unit := do
  let first := locateMem a (m / 8) .write
  let second := locateMem (a.plus (m / 8)) (n / 8) .write
  let storeBoth := fun (x y : Sem Loc) =>
    void (inTurn .laterFaultFirst (do storeAs .bytewise .plain (← x) low)
      (do storeAs .bytewise .plain (← y) high))
  if !(← shows .partOrderFree) then do
    when careful (void (locateBoth first second))
    storeAs .bytewise .plain (← first) low
    storeAs .bytewise .plain (← second) high
  else if ← shows .partialStoreOnFault then storeBoth first second else do
    let locs ← locateBoth first second
    storeBoth (pure locs.1) (pure locs.2)

/-- A segment fault may be reported first. -/
def misalignedGp (a : Address) (bytes : Nat) : Sem Unit := do
  whenShown .segmentBeforeAlignment (void (linearAddress a.seg (← effectiveAddress a) bytes .read))
  gp

def requireAligned (a : Address) (bytes : Nat) : Sem Unit := do
  when ((← linearStart a).toNat % bytes != 0) (misalignedGp a bytes)

def checkAlignedWrap (a : Address) : Sem Unit := do
  let wraps := a.addressSize == .b32 && !(← regs).in64BitMode && 32 ≤ᵇ (← overhang a 64)
  whenShownIf .alignedWrapFaults wraps (raise (Segmentation.fault a.seg))

/-! ## Operands -/

def RegMem.read : RegMem sz → Sem (Bits sz.bits)
  | .reg r => readReg r
  | .mem a => readMem sz a

def RegImm.read : RegImm sz → Sem (Bits sz.bits)
  | .reg r => readReg r
  | .imm v => pure v

def RegMemImm.read : RegMemImm sz → Sem (Bits sz.bits)
  | .reg r => readReg r
  | .mem a => readMem sz a
  | .imm v => pure v

def ShiftCount.read : ShiftCount → Sem (Bits 8)
  | .cl => readGpr .b8 .rcx
  | .imm k => pure k

def RegMem.write : RegMem sz → Bits sz.bits → Sem Unit
  | .reg r, v => writeReg r v
  | .mem a, v => writeMem sz a v

def GprMem.read (sz : Size) : GprMem → Sem (Bits sz.bits)
  | .reg r => readGpr sz r
  | .mem a => readMem sz a
  | .anyRsp => do if ← shows .evexMisreadsRsp then anyBits sz.bits else readGpr sz .rsp

def GprMem.write (sz : Size) : GprMem → Bits sz.bits → Sem Unit
  | .reg r, v => writeGprZx r v
  | .mem a, v => writeMem sz a v
  | .anyRsp, v => writeGprZx .rsp v

def TwoOperands.left : TwoOperands sz → RegMem sz
  | .reg r _ => .reg r
  | .mem a _ => .mem a

def TwoOperands.readRight : TwoOperands sz → Sem (Bits sz.bits)
  | .reg _ x => x.read
  | .mem _ x => x.read

def RegMem.rmwDest (lock : Lock) : RegMem sz → RmwDest sz
  | .reg r => .reg r
  | .mem a => .mem lock a

def Ndd.unlocked : Ndd (RegMem sz) (RegMem sz) → Ndd (RmwDest sz) (RegMem sz)
  | .inPlace x => .inPlace (x.rmwDest .unlocked)
  | .into dst src => .into dst src

def Ndd.dest : Ndd (RmwOperands sz) (TwoOperands sz) → Ndd (RmwDest sz) (RegMem sz)
  | .inPlace (.reg r _) => .inPlace (.reg r)
  | .inPlace (.mem lock a _) => .inPlace (.mem lock a)
  | .into dst operands => .into dst operands.left

def Ndd.readSource : Ndd (RmwOperands sz) (TwoOperands sz) → Sem (Bits sz.bits)
  | .inPlace (.reg _ x) => x.read
  | .inPlace (.mem _ _ x) => x.read
  | .into _ operands => operands.readRight

/-! ## Read-modify-write operands -/

/-- A load and then a store, which other processors may come between. -/
def loadThenStore {n : Nat} (a : Address) (f : Bits n → Bits n) : Sem (Bits n) := do
  let loc ← locateMem a (n / 8) .write
  let old ← load n loc
  let target ← if ← shows .rmwTranslatesTwice then locateMem a (n / 8) .write else pure loc
  store target (f old)
  pure old

/-- Locate an operand again. If that faults now, `keep` runs before the fault. -/
def faultLate (a : Address) (bytes : Nat) (kind : AccessKind) (keep : Sem Unit) : Sem Unit :=
  beforeFault (void (locateMem a bytes kind)) keep

/-- Make the current flags survive a fault. -/
def persistFlags : Sem Unit := do
  let flags := (← regs).flags
  persist fun r => { r with flags := flags }

/-- An unlocked update may fault with the `flags` for the value it loaded. -/
def memFlagsFirst {n : Nat} (a : Address) (flags : Bits n → Sem Unit) : Lock → Sem Unit
  | .locked => pure ()
  | .unlocked => whenShown .flagsBeforeStore do
    let old ← load n (← locateMem a (n / 8) .write)
    faultLate a (n / 8) .write do
      flags old
      persistFlags

def RmwDest.flagsFirst (flags : Bits sz.bits → Sem Unit) : RmwDest sz → Sem Unit
  | .reg _ => pure ()
  | .mem lock a => memFlagsFirst a flags lock

def Ndd.flagsFirst (flags : Bits sz.bits → Sem Unit) : Ndd (RmwDest sz) (RegMem sz) → Sem Unit
  | .inPlace t => t.flagsFirst flags
  | .into _ _ => pure ()

def locateLocked (a : Address) (bytes : Nat) : Sem Loc := do
  let loc := locateMem a bytes .write
  let split := crossesLine (← linearStart a).toNat bytes
  if split then do pure (← par (lockingBus loc) checkSplitLock).1 else loc

def modifyMem {n : Nat} (lock : Lock) (a : Address) (f : Bits n → Bits n) : Sem (Bits n) := do
  if lock == .locked then do lockedRmw (← locateLocked a (n / 8)) f
  else loadThenStore a f

/-- Apply `f` to the operand and return its old value; one indivisible step if locked. -/
def RmwDest.modify : RmwDest sz → (Bits sz.bits → Bits sz.bits) → Sem (Bits sz.bits)
  | .reg r, f => do
    let old ← readReg r
    writeReg r (f old)
    pure old
  | .mem lock a, f => modifyMem lock a f

def Ndd.modify :
    Ndd (RmwDest sz) (RegMem sz) → (Bits sz.bits → Bits sz.bits) → Sem (Bits sz.bits)
  | .inPlace t, f => t.modify f
  | .into dst src, f => do
    let a ← src.read
    writeGprZx dst (f a)
    pure a

/-- Apply `f` and set the flags from the old and new values. -/
abbrev Ndd.modifyWithFlags (dst : Ndd (RmwDest sz) (RegMem sz)) (f : Bits sz.bits → Bits sz.bits)
    (flags : (old new : Bits sz.bits) → Sem Unit) : Sem Unit := do
  dst.flagsFirst fun a => flags a (f a)
  let a ← dst.modify f
  flags a (f a)

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.SegmentLoad
public import X86.Sem.Fault
public import X86.Syntax.General
public import X86.Insn.ReadWrite

/-! Loading data and stack segment registers, and inspecting descriptors without loading them.
SDM 3A 6.6 and 6.10, APM 2 4.10 and 6.4. -/

@[expose] public section
namespace X86.Insn
open Sem

def LoadableSeg.load (dst : LoadableSeg) (s : Selector) : Sem Unit := do
  let protectedLoad := if dst.seg == .ss then loadStack s else loadData dst.seg s
  setSegment dst.seg (← if (← regs).in8086Mode then realSegment dst.seg s else protectedLoad)
  let r ← regs
  when (dst.seg == .ss && r.cs.codeSize == .code32) (setStack (r.gpr.get .rsp))

/-- Of consecutive delays only the first is sure. SDM 3A 7.8.3. -/
def delayInterrupts : Sem Unit := do
  let delay := modifyRegs fun r => { r with interruptShadow := .movSs }
  match (← startRegs).interruptShadow with
  | .none => delay
  | .sti => whenShown .movSsShadowAfterSti delay
  | .movSs => whenShown .movSsShadowAfterMovSs delay

def LoadableSeg.loadAlone (dst : LoadableSeg) (s : Selector) : Sem Unit := do
  dst.load s
  when (dst.seg == .ss) delayInterrupts

/-- Start the instruction again, with interrupts no longer delayed. -/
def endDelay : Sem Unit := do
  let start ← startRegs
  modifyRegs fun _ => { start with interruptShadow := .none }

/-- On AMD a second load of SS may end the delay, or lose a held trap while stepping. -/
def LoadableSeg.moveFrom (dst : LoadableSeg) (src : Sem Selector) : Sem Unit := do
  let delayed := dst.seg == .ss && (← startRegs).interruptShadow != .none
  let doubtful := delayed && (← quirk .stackLoadEndsDelay)
  let ends ← anyBoolIf doubtful
  if ends then endDelay else do
    let r ← regs
    when (doubtful && r.systemFlags.tf && r.trapDue && !r.in8086Mode)
      (unlessShown .heldTrapFree (modifyRegs fun s => { s with breakpointDue := .no }))
    dst.loadAlone (← src)

def RegMem16.write (v : Bits 64) : RegMem16 → Sem Unit
  | .reg size r => writeGpr size.size r (Bits.zext size.bits v)
  | .mem a => writeMem .b16 a (Bits.zext 16 v)

def RegMem16.writeSelector (dst : RegMem16) (s : Selector) : Sem Unit :=
  dst.write (Bits.zext 64 s.toBits)

def BaseSeg.seg : BaseSeg → Seg
  | .fs => .fs
  | .gs => .gs

def BaseSeg.segment (x : BaseSeg) : Sem Segment := do
  let r ← regs
  udIf (!r.cr4.fsgsbase)
  pure (r.segment x.seg)

structure FarAddress where
  selector : Selector
  offset : Bits 64

def readFarAddress (size : Size) (a : Address) : Sem FarAddress := do
  let width := if size == .b64 && (← quirk .farOffsetAtMost32) then Size.b32 else size
  let (offset, selector) ←
    loadInTurn .laterFaultFirst (readMem width a) (readMem .b16 (a.plus width.bytes))
  pure ⟨.ofBits selector, Bits.zext 64 offset⟩

def FarPointer.follow {size : Size} (transfer : Selector → Sem (Bits 64) → Sem Unit) :
    FarPointer size → Sem Unit
  | .mem a => do
    let pointer ← readFarAddress size a
    transfer pointer.selector do return (← loadLate pointer (readFarAddress size a)).offset
  | .imm selector offset => do
    let before := (← regs).cet
    transfer (.ofBits selector) (pure (Bits.zext 64 offset))
    let r ← regs
    whenShownIf .directFarUntracked r.tracking
      (setTracker { r with cet := before }.cetControl.tracker)

/-- The whole slot may be used even where a selector usually takes 16 bits of it. -/
def selectorWidth (slot : Size) : Sem Size := do
  if ← quirk .selectorSlotNarrow then do
    let user := (← regs).inUserMode && !(← regs).inV86Mode
    let whole ← shows (if user then .selectorFillsSlot else .kernelSelectorFillsSlot)
    pure (if whole then slot else .b16)
  else pure slot

def stackSelector (size : Size) (offset : Nat) : Sem Selector := do
  pure (.ofBits (Bits.zext 16 (← stackWord (← selectorWidth size) offset)))

def popSelector (size : Size) : Sem Selector := do
  let s ← stackSelector size 0
  moveStack (Bits.ofNat 64 size.bytes)
  pure s

def pushSelector (size : Size) (s : Selector) : Sem Unit := do
  let width ← if size == .b32 then selectorWidth size else pure size
  moveStack (-Bits.ofNat 64 (size.bytes - width.bytes))
  pushValue (Bits.zext width.bits s.toBits)

/-- Tables and gates take two entries, and the second must have type zero. -/
def wellFormedPair (s : Selector) : Sem Bool := do
  pure ((← findDescriptor s 1).any fun upper => upper.type == 0#5)

/-- The descriptor, if this privilege level may see it. -/
def visibleDescriptor (s : Selector) : Sem (Option Descriptor) := do
  let cpl := (← regs).cpl
  pure ((← findDescriptor s 0).filter fun d =>
    if d.isSystem then visibleAt cpl s d.dpl else (d.segment s).usableAt cpl)

/-- Set ZF to whether the descriptor is visible and `accepted`; if so, `report` on it. If
`paired`, it may have a second entry. -/
def queryDescriptor (src : RegMem .b16) (paired : Bool)
    (accepted : Selector → Descriptor → Sem Bool) (report : Descriptor → Sem Unit) : Sem Unit := do
  udIn8086Mode
  let s := Selector.ofBits (← src.read)
  readingAhead (if paired && (← regs).efer.lma then [void (findDescriptor s 1)] else []) do
    match ← visibleDescriptor s with
    | none => setFlag .zf false
    | some d => do
      let ok ← accepted s d
      setFlag .zf ok
      when ok (report d)

def verifySegment (src : RegMem .b16) (allows : Segment → Bool) : Sem Unit :=
  queryDescriptor src false (fun s d => pure (!d.isSystem && allows (d.segment s))) fun _ => pure ()

/-- On AMD the memory form may run in an 8086 mode, against APM 3 VERW. -/
def execVerw : RegMem .b16 → Sem Unit
  | .reg r => verifySegment (.reg r) Segment.writable
  | .mem a => do
    if (← regs).in8086Mode && (← quirk .verwWithoutProtection) then do
      let free ← shows (.free .realVerw)
      when free (maybe udIn8086Mode)
      let s := Selector.ofBits (← readMem .b16 a)
      if free then do
        maybe (void (findDescriptor s 0))
        setFlag .zf (← anyBool)
      else do
        setFlag .zf ((← visibleDescriptor s).any fun d => !d.isSystem && (d.segment s).writable)
    else verifySegment (.mem a) Segment.writable

/-- Only 64-bit code checks the type of a table's second entry. APM 3 LSL. -/
def hasLimit (s : Selector) (d : Descriptor) : Sem Bool := do
  let r ← regs
  if d.isTable r && r.in64BitMode then wellFormedPair s
  else if ← showsIf .larLslSecondEntryInLimit (d.isTable r && r.efer.lma) then do
    pure (← findDescriptor s 1).isSome
  else pure (d.isTable r || !d.isSystem)

def hasRights (s : Selector) (d : Descriptor) : Sem Bool := do
  let r ← regs
  let gate := d.hasType r Descriptor.callGate || d.isTaskGate r
  if ← showsIf .larSkipsSecondEntry (r.efer.lma && (gate || d.isTable r)) then pure true
  else if !gate then hasLimit s d
  else if r.efer.lma then wellFormedPair s else pure true

def accessRights (d : Descriptor) : Sem (Bits 32) := do
  let rights := d.bits.slice 32 32 &&& 0xFFFF00#32
  if ← shows .larFreesLimit then do pure (rights.splice 16 (← anyBits 4))
  else pure rights

def mayRefuseSegment : RegMem .b16 → Sem Unit
  | .reg _ => pure ()
  | .mem a => do
    whenShownIf .arplNeedsWritable (!((← regs).segment a.seg).writable)
      (void (linearPart a 0 2 .write))

def SegmentInstr.run : SegmentInstr → Sem Unit
  | .movToSeg dst src => dst.moveFrom do return .ofBits (← src.read)
  | .movFromSeg dst src => do dst.writeSelector ((← regs).segment src).selector
  | .pushSeg size src => do pushSelector size.size ((← regs).segment src).selector
  | .popSeg size dst => dst.moveFrom (popSelector size.size)
  | .loadFar size seg dst src => do  -- LDS LES LFS LGS LSS
    let read := withRegs (← regs) (readFarAddress size.size src)
    let pointer ← read
    seg.load pointer.selector
    writeGpr size.size dst (Bits.zext size.bits (← loadLate pointer read).offset)
  | .readBase size dst src => do  -- RDFSBASE RDGSBASE
    writeGpr size.size dst (Bits.zext size.bits (← src.segment).base)
  | .writeBase size dst src => do  -- WRFSBASE WRGSBASE
    let old ← dst.segment
    let base := Bits.zext 64 (← readGpr size.size src)
    gpIf (!Segmentation.canonical (← regs) base)
    setSegment dst.seg { old with base := base }
  | .lar size dst selector =>
    queryDescriptor selector true hasRights fun d => do
      writeGpr size.size dst (Bits.zext size.bits (← accessRights d))
  | .lsl size dst selector =>
    queryDescriptor selector true hasLimit fun d =>
      writeGpr size.size dst (Bits.zext size.bits d.limit)
  | .verr selector => verifySegment selector Segment.readable
  | .verw selector => execVerw selector
  | .arpl dst src => do
    udIn8086Mode
    let level := (Selector.ofBits (← readGpr .b16 src)).rpl
    mayRefuseSegment dst
    let s := Selector.ofBits (← dst.read)
    let raised := Bits.ult s.rpl level
    when raised (dst.write { s with rpl := level }.toBits)
    setFlag .zf raised

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access
public import X86.Sem.Stack
public import X86.State.Descriptor

/-! The ways a segment register changes. A load reads the 8-byte descriptor that its selector names,
checks it, marks it accessed and keeps its fields. SDM 3A 3.4.5 and 6.6, APM 2 4.7 and 4.8. -/

@[expose] public section
namespace X86
open Sem

/-- Whether the fault for a table entry at a refused address usually names nothing. -/
def Sem.namesNothing (startsCanonical : Bool) : Exception → Sem Bool
  | .invalidTss _ => quirk .taskSlotUnnamed
  | _ => do return startsCanonical && (← quirk .straddlingEntryUnnamed)

/-- Bytes of a system table; `outside` is raised if they pass its limit. A refused address
raises it too, or a protection fault that names nothing. -/
def SystemTable.locate (t : SystemTable) (offset size : Nat) (kind : AccessKind)
    (outside : Exception) : Sem Loc := do
  let r ← regs
  let width := r.systemWidth
  let start := width.wrap (t.base + Bits.ofNat 64 offset)
  let refused : Sem Unit := do
    let unnamed ← usually .errorCodeFree (← namesNothing (Segmentation.canonical r start) outside)
    raise (if unnamed then outside.withoutIndex else outside)
  raiseIf (t.limit.toNat + 1 <ᵇ offset + size) outside
  whenShownIf (baseCheck width) (!Segmentation.canonicalBase r t.base) refused
  locateLinear r start size ⟨kind, .implicit, width⟩ refused

def SystemTable.read (t : SystemTable) (n offset : Nat) (outside : Exception) :
    Sem (Bits n) := do
  load n (← t.locate offset (n / 8) .read outside)

namespace Sem

/-- The 8 bytes `k` entries after the one `s` names. After INIT the local table has a null
selector but is not empty, and may be used. SDM 3A 12.1.1, APM 2 14.1.3. -/
def readDescriptor (s : Selector) (k : Nat) (external : Bool) : Sem Descriptor := do
  let r ← regs
  let missing := Exception.generalProtection ⟨.segment s, external⟩
  raiseIf s.isNull missing
  whenShownIf .nullLdtrRefused (s.isLocal && r.ldtr.selector.isNull) (raise missing)
  let index := s.index.toNat + k
  let wraps ← showsIf .tableIndexWraps (index == 8192)
  return ⟨← (s.table r).read 64 (if wraps then 0 else 8 * index) missing⟩

/-- `none` in place of a protection fault. One that names nothing may be raised. -/
def findDescriptor (s : Selector) (k : Nat) : Sem (Option Descriptor) :=
  onFault (do return some (← readDescriptor s k false)) fun e =>
    match e.protectionIndex with
    | none => raise e
    | some .none => do
      whenShown .refusedProbeFaults (raise e)
      pure none
    | some _ => pure none

def markDescriptor {n : Nat} (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) := do
  unlessShown .markKeepsBuffer (fence .drain)
  implicitRmw loc f

/-- Mark one bit of the type unless the descriptor is `spared`, and return `known` with the bytes
that the write replaced. The whole descriptor may be written, as one lock. SDM 3A 11.1.2.1. -/
def markType (s : Selector) (external : Bool) (bit : Nat) (v : Bool) (known : Bits 64)
    (spared : Bits 64 → Bool) : Sem (Bits 64) := do
  let mark := fun (d : Bits 64) => if spared d then d else d.setBit (40 + bit) v
  let outside := Exception.generalProtection ⟨.segment s, external⟩
  let table := s.table (← regs)
  let start := 8 * s.index.toNat
  let split := crossesLine (table.base.toNat + start) 8
  let place := fun offset size =>
    let loc := table.locate (start + offset) size .write outside
    if split then lockingBus loc else loc
  let markByte : Sem (Bits 64) := do
    let typeByte ← place 5 1
    when split reportBusLock
    let old ← markDescriptor typeByte fun (b : Byte) => (mark (known.splice 40 b)).slice 40 8
    pure (known.splice 40 old)
  let checked := if bit == 0 then shows .descriptorCheckedWhole else showsBare .taskCheckedWhole
  if !(← checked) then markByte
  else do
    when split (maybe checkSplitLock)
    let whole ← place 0 8
    when (crossesLine (whole.headD 0) 8) do
      checkSplitLock
      whenShownIf .markLocksBus (← detectsBusLocks) (noteBusLock (whole.headD 0) 8)
    if ← anyBool then markByte else markDescriptor whole mark

/-- Returns whether the task was busy. -/
def markBusy (s : Selector) (busy : Bool) : Sem Bool := do
  pure ((← markType s false 1 busy 0#64 fun _ => false).bit 41)

/-- Accept a segment that is `valid`; `absent` is raised if it is not present. A descriptor that
changed before its mark may be used, and checked, as it was at the mark, and left unmarked if it
is refused. -/
def admitSegment (s : Selector) (external : Bool) (valid : Segment → Bool)
    (absent : ErrorCode → Exception) (d : Descriptor) : Sem Segment := do
  let code : ErrorCode := ⟨.segment s, external⟩
  let checked := fun (x : Descriptor) => do
    raiseIf (x.isSystem || !valid (x.segment s)) (.generalProtection code)
    raiseIf (!x.present) (absent code)
    pure (x.segment s)
  let first ← checked d
  let refused := fun (x : Descriptor) => x.isSystem || !valid (x.segment s) || !x.present
  let spares ← showsIf .systemChecksReorder (!d.accessed)
  let marked ← if d.accessed then pure d.bits
    else markType s external 0 true d.bits fun x => spares && refused ⟨x⟩
  if spares || (← showsIf .systemChecksReorder (marked != d.bits)) then checked ⟨marked⟩
  else pure first

def loadSegment (s : Selector) (external : Bool) (valid : Segment → Bool)
    (absent : ErrorCode → Exception) : Sem Segment := do
  admitSegment s external valid absent (← readDescriptor s 0 external)

/-- In the 8086 modes a selector is an address divided by 16. The limit and type stay.
SDM 3B 23.1.1, APM 2 4.1. -/
def realSegment (seg : Seg) (s : Selector) : Sem Segment := do
  pure { (← regs).segment seg with selector := s, base := Bits.zext 64 (s.toBits ++ 0#4) }

/-- For the current level and mode. Only privileged 64-bit code may have a null stack segment. -/
def loadStack (s : Selector) : Sem Segment := do
  let r ← regs
  let nullAllowed := r.in64BitMode && !r.inUserMode
  if s.isNull && nullAllowed && (s.rpl == r.cpl || (← quirk .nullStackIgnoresRpl)) then
    pure { Segment.null r.cpl with selector := s }
  else loadSegment s false (fun d => d.writable && d.dpl == r.cpl && s.rpl == r.cpl) .stackFault

/-- The base after a null selector is loaded over `old`: `usual`, or on AMD without
`nullSelectorClearsBase`, `old` or 0 as `d` decides. APM 2 4.5.1 and 4.5.3. -/
def nullBase (d : Choice) (old usual : Bits 64) : Sem (Bits 64) := do
  let loose := (← quirk .nullSelectorBaseLoose) && !(← cpu).has .nullSelectorClearsBase
  if loose then do pure (if ← shows d then old else 0#64) else pure usual

def loadData (seg : Seg) (s : Selector) : Sem Segment := do
  let cpl := (← regs).cpl
  if s.isNull then do
    let base ← nullBase .nullSelectorKeepsBase ((← regs).segment seg).base 0#64
    pure { Segment.null s.rpl with base := base }
  else loadSegment s false (fun d => d.readable && d.usableAt cpl) .segmentNotPresent

def setSegment (seg : Seg) (s : Segment) : Sem Unit := modifyRegs fun r => r.setSegment seg s

def swapGs : Sem Unit :=
  modifyRegs fun r => { r with gs.base := r.kernelGsBase, kernelGsBase := r.gs.base }

/-- Make a segment null as a side effect of a transfer. It usually keeps its base. -/
def dropSegment (seg : Seg) : Sem Unit := do
  let s := (← regs).segment seg
  let base ← nullBase .droppedSegmentKeepsBase s.base s.base
  setSegment seg { s with selector := .null ring0, kind := .unusable, base := base }

/-- A selector in a wider slot, with any bits above it. -/
def padded (s : Selector) : Sem (Bits 64) := do return (← anyBits 48) ++ s.toBits

def noteFarTransfer : Sem Unit := do when (← quirk .farTransferEndsMonitor) (setMonitored [])

def jumpReal (cs : Selector) (rip : Bits 64) : Sem Unit := do
  noteFarTransfer
  setSegment .cs (← realSegment .cs cs)
  jump rip

/-- An exit from narrower code may clear the upper half of RSP. -/
def mayDropUpperRsp : Sem Unit := do
  let r ← regs
  whenShownIf .upperRspDropped (!r.in64BitMode && r.gpr.get .rsp >>> 32 != 0#64) clearUpperRsp

/-- Load CS, which selects the mode. Entering 64-bit code may clear the upper half of RSP.
In a guest it need not, as an entry may have loaded that half. -/
def selectCode (cs : Segment) (cpl : Bits 2) : Sem Unit := do
  let old ← regs
  let from32 := old.cs.codeSize == .code32 && stackBits old == 32
  let clear := if old.virt.inGuest then maybe clearUpperRsp else clearUpperRsp
  noteFarTransfer
  modifyRegs fun r => { r with cs := { cs with selector.rpl := cpl }, cpl := cpl }
  when (!old.in64BitMode && (← regs).in64BitMode && old.gpr.get .rsp >>> 32 != 0#64) do
    if from32 || (← quirk .narrowEntryClearsRsp) then unlessShown .upperRspFree clear
    else whenShown .upperRspDropped clearUpperRsp

/-- Entering 64-bit code from narrower code leaves the upper halves of RAX to RDI undefined,
though processors keep them. SDM 1 3.4.1.1, APM 1 3.1.2.4. -/
def widenFrom (old : Regs) : Sem Unit := do
  when (!old.in64BitMode && (← regs).in64BitMode) (usuallyKeepUpperHalves .upperHalvesLost)

def setCode (cs : Segment) (cpl : Bits 2) : Sem Unit := do
  let old ← regs
  selectCode cs cpl
  widenFrom old

end Sem
end X86

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Insn.Xsave.Area
public import X86.Syntax.System

/-! Managing x87 and vector state. SDM 1 10.5 and 13.6 to 13.12, APM 2 11.4.4 and 11.5. -/

@[expose] public section
namespace X86
open Insn Sem

/-- Forget the components that are no longer as the restore left them. AMD does not count MXCSR
with the SSE registers, as in the standard layout. -/
def XrstorInfo.unmodified (view : XsaveView) (r : Regs) (last : XrstorInfo) : XrstorInfo :=
  let format :=
    if view.cpu.hasQuirk .mxcsrSavedApart then .standard else XsaveFormat.ofBits last.xcompBv
  let same := fun (mode : Mode) =>
    XsaveComponent.agrees { view with format := format, mode := mode } r
      (r.withXsaveState last.result)
  let kept := fun (mode : Mode) (set : Bits 64) =>
    XsaveComponent.toBits ((XsaveComponent.among set).filter (same mode))
  let narrow := kept .compat32 (last.components >>> 32)
  { last with components := kept view.mode last.components ||| narrow <<< 32 }

/-- Without CR4.OSFXSR, a later save may miss that FXRSTOR loaded MXCSR with 1F80H.
SDM 2A FXRSTOR. -/
def XrstorInfo.afterFxrstor (r : Regs) (last : XrstorInfo) : XrstorInfo :=
  if r.cr4.osfxsr || r.mxcsr.toBits != Mxcsr.initial.toBits then last
  else { last with result.mxcsr := r.mxcsr }

namespace Insn

/-- The fields of FXSAVE and FXRSTOR. Without CR4.OSFXSR the SSE registers, MXCSR or both may be
left out, and EFER.FFXSR leaves out the registers in a 64-bit kernel. -/
def legacyFields (pointers : Size32Up) (a : Address) : Sem (List XsaveField) := do
  let r ← regs
  requireAreaAligned a 16
  let view ← areaView pointers .standard
  let fast := r.efer.ffxsr && r.in64BitMode && r.cpl == ring0
  let wide := !fast && (r.cr4.osfxsr || (← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr)))
  let registers := if wide then [XsaveComponent.x87, .sse] else [.x87]
  let controls :=
    if ← showsIf .fxsaveWithoutSseFree (!r.cr4.osfxsr) then [] else [XsaveComponent.sse]
  pure (registers.flatMap (XsaveComponent.fields view) ++ view.looseFields controls)

def touchLegacy (a : Address) (kind : AccessKind) : Sem Unit :=
  touchSmallArea a kind headerStart [(headerStart - 1, 1), (0, 1)]

/-- MXCSR, and perhaps what lies before it, is checked before the rest unless `mxcsrCheckFree`. -/
def execFxrstor (pointers : Size32Up) (a : Address) : Sem Unit := do
  let fields ← legacyFields pointers a
  let probe := do
    touchLegacy a .read
    -- The tags may be read before MXCSR.
    maybe (void (locatePart a 4 4 .read))
    let upwards ← showsIf .accessesReorder (← quirk .areaProbedUpwards)
    let early := fun (k : Nat) => k == mxcsrStart || (upwards && k <ᵇ mxcsrStart)
    unlessShown .mxcsrCheckFree
      (Sem.forM (fun c => when (early c.offset) (void (c.load a))) fields)
  restoreFields false probe (loadedFrom a fields)
  modifyRegs fun r => { r with xrstorInfo := r.xrstorInfo.map (XrstorInfo.afterFxrstor r) }

/-- The choice under which an area is checked in any order. -/
def areaDoubt (supervisor : Bool) : Choice :=
  if supervisor then .supervisorAreaChecksFree else .areaChecksFree

/-- The components the instruction may act on. -/
def enabledComponents (supervisor : Bool) (a : Address) : Sem (Bits 64) := do
  let r ← regs
  when supervisor requireCpl0
  requireAreaAligned a 64
  pure (if supervisor then r.xcr0.toBits ||| r.xss else r.xcr0.toBits)

/-- Those selected by EDX:EAX. Components that no manual describes are not modelled, such as one
of over 8 bytes in the place of PKRU. -/
def requestedComponents (enabled : Bits 64) : Sem (Bits 64) := do
  let requested := enabled &&& (← readEdxEax)
  stuckUnless (XsaveComponent.toBits (XsaveComponent.among requested) == requested)
  stuckUnless (!requested.bit 9 || (← cpu).componentSize 9 ≤ᵇ 8)
  pure requested

/-- A component in its initial state may be reported as in use. -/
def inUse (view : XsaveView) (ks : List XsaveComponent) : Sem (List XsaveComponent) := do
  let r ← savedRegs
  dropAny (XsaveComponent.agrees view r r.xsaveInitial) ks

def areaAddress (a : Address) : Sem (Bits 64) := do
  pure (Segmentation.untag (← regs) (← linearStart a))

/-- A component may be skipped if the last restore was from this area and still lists it. -/
def modifiedSince (view : XsaveView) (a : Address) (ks : List XsaveComponent) :
    Option XrstorInfo → Sem (List XsaveComponent)
  | none => pure ks
  | some last => do
    let same := last.cpl == (← regs).cpl && last.inGuest == (← regs).virt.inGuest &&
      last.address == (← areaAddress a) && last.xcompBv == view.format.toBits
    let listed := if view.mode.is64Bit then last.components else last.components >>> 32
    dropAny (fun k => same && k.isIn listed) ks

def SaveOp.format (requested : Bits 64) : SaveOp → XsaveFormat
  | .xsave | .xsaveopt => .standard
  | .xsavec | .xsaves => .compacted requested

def SaveOp.written (view : XsaveView) (a : Address) (requested used : List XsaveComponent) :
    SaveOp → Sem (List XsaveComponent)
  | .xsave => pure requested
  | .xsavec => pure used
  | .xsaveopt | .xsaves => do modifiedSince view a used (← regs).xrstorInfo

/-- MXCSR is stored apart from the SSE registers in the standard layout, and by AMD's XSAVES
when it skips them. -/
def SaveOp.looseFields (view : XsaveView) (requested skipped : List XsaveComponent) :
    SaveOp → List XsaveField
  | .xsaves =>
    if view.cpu.hasQuirk .mxcsrSavedApart && skipped.contains .sse then [.mxcsr view.cpu] else []
  | .xsave | .xsaveopt | .xsavec => view.looseFields requested

/-- The first word of a standard header may be checked for reading before it is written. -/
def headerWrites (a : Address) (requested used : Bits 64) : XsaveFormat → Sem (List AreaWrite)
  | .standard => pure [
    ⟨headerStart, 0, fun _ => do
      when (← usually .areaChecksFree (← quirk .areaProbedUpwards)) do
        whenShown .partialStoreOnFault (void (locatePart a headerStart 8 .read))⟩,
    ⟨headerStart, 8, fun loc => do
      let again := do loadAs .bytewise 64 (← locatePart a headerStart 8 .read)
      let old ← if ← shows .partialStoreOnFault then again else loadAs .bytewise 64 loc
      storeAs .bytewise .plain loc ((old &&& ~~~requested) ||| used)⟩]
  | .compacted present => do
    let format := (XsaveFormat.compacted present).toBits
    pure ((← valueWrites headerStart 8 (Bits.zext 512 used))
      ++ (← valueWrites (headerStart + 8) 8 (Bits.zext 512 format)))

/-- Any values for the first word of an untracked component and some of the others. Bit 0 of trace
state is clear, since tracing is off. -/
def XsaveComponent.anyWrites (view : XsaveView) (k : XsaveComponent) : Sem (List AreaWrite) :=
  let start := k.start view
  dropAny (·.offset != start) ((List.range (view.cpu.componentSize k.number / 8)).map fun i =>
    ⟨start + 8 * i, 8, fun loc => do
      let x ← anyBits 64
      storeAs .bytewise .plain loc (if k == .pt && i == 0 then x.setBit 0 false else x)⟩)

def movesMxcsr (compacted : Bool) (set : Bits 64) : Bool :=
  XsaveComponent.sse.isIn set || (!compacted && XsaveComponent.avx.isIn set)

/-- The first byte that these components use, up to the header. -/
def firstUsed (used : Bits 64) (format : XsaveFormat) : Nat :=
  if XsaveComponent.x87.isIn used then 0
  else if movesMxcsr format.isCompacted used then mxcsrStart else headerStart

/-- The end that a save checks. Only XSAVE counts tile data that XFD disables. -/
def SaveOp.probedEnd (view : XsaveView) (requested live : Bits 64) : SaveOp → Nat
  | .xsave => view.extent requested
  | .xsaveopt => if live == requested then view.extent live else XsaveComponent.tiledata.start view
  | .xsavec | .xsaves => view.extent live

/-- Saving user-interrupt state turns notifications off, perhaps even if the save is skipped or
faults. SDM 1 13.5.11. -/
def execXsave (op : SaveOp) (pointers : Size32Up) (a : Address) : Sem Unit := do
  let requested ← requestedComponents (← enabledComponents (op == .xsaves) a)
  let view ← areaView pointers (op.format requested)
  let live := requested &&& ~~~(← regs).xfd
  let last := op.probedEnd view requested live - 1
  probeArea (areaDoubt (op == .xsaves)) a .write (view.extent requested) 1 [0, last]
    [last, firstUsed requested view.format]
  let ks := XsaveComponent.among requested
  let used ← inUse view (XsaveComponent.among live)
  modifyRegs fun r => { r with xrstorInfo := r.xrstorInfo.map (XrstorInfo.unmodified view r) }
  let written ← op.written view a ks used
  let fields := (written.filter (·.tracked)).flatMap (XsaveComponent.fields view)
  let loose := op.looseFields view ks (used.filter fun k => !written.contains k)
  let unknown ← Sem.mapM (XsaveComponent.anyWrites view) (written.filter (!·.tracked))
  let saved ← savedRegs
  when (used.contains .uintr) (maybe stopNotifications)
  writeArea .accessesReorder a ((← fieldWrites saved (fields ++ loose)) ++ unknown.flatten
    ++ (← headerWrites a requested (XsaveComponent.toBits used) view.format))
  when (written.contains .uintr) stopNotifications

/-- The first word of a header lists the saved components. -/
def xstateBv (header : Bits 512) : Bits 64 := header.zext 64

def xcompBv (header : Bits 512) : Bits 64 := header.lane 64 1

def namesCompacted (header : Bits 512) : Bool := header.bit 127

/-- Word `k` of the header, in its place. -/
def headerWord (a : Address) (k : Nat) : Sem (Bits 512) := do
  pure ((← loadPart a (headerStart + 8 * k) 8) <<< (64 * k))

/-- The second word, which may be refused at once if it names a component that is not enabled. -/
def formatWord (doubt : Choice) (enabled : Bits 64) (a : Address) : Sem (Bits 512) := do
  let word ← headerWord a 1
  let refused := namesCompacted word && !Bits.subsetOf ((xcompBv word).setBit 63 false) enabled
  unlessShown doubt do gpIf (refused && !(← quirk .headerReadWhole))
  pure word

/-- Refuse a bad header. The last 40 bytes of a standard one may be ignored. SDM 1 13.8. -/
def checkHeader (op : RestoreOp) (enabled : Bits 64) (header : Bits 512) : XsaveFormat → Sem Unit
  | .standard => do
    gpIf
      (op == .xrstors || !Bits.subsetOf (xstateBv header) enabled || header.slice 64 128 != 0#128)
    whenShownIf .headerTailChecked (header >>> 192 != 0#512) gp
  | .compacted present => do
    gpIf ((op == .xrstor && !(← cpu).has .xsavec) || !Bits.subsetOf present enabled)
    gpIf (!Bits.subsetOf (xstateBv header) present || header >>> 128 != 0#512)

/-- User-interrupt state faults if it is loaded while notifications are on, and may fault if it is
reset (SDM 1 13.5.11). Any value of an untracked component may be refused. -/
def XsaveComponent.source (k : XsaveComponent) (a : Address) (saved : Bool) (c : XsaveField) :
    Sem RegUpdate := do
  let busy := k == .uintr && (← regs).uintr.uinv != 0#8
  gpIf (busy && saved)
  mayGpIf (busy || (saved && !k.tracked))
  if saved then c.load a else c.reset

/-- A later save may skip the components noted here. SDM 1 13.8.3. -/
def noteRestore (view : XsaveView) (a : Address) (requested loaded : Bits 64) : Sem Unit := do
  let address ← areaAddress a
  let word := view.format.toBits
  let kept := if !view.mode.is64Bit then requested else loaded
  let listed := kept ||| kept <<< 32
  modifyRegs fun r =>
    { r with xrstorInfo := some ⟨r.cpl, r.virt.inGuest, address, word, listed, r.xsaveState⟩ }

/-- The header, the ends of the area and XFD are checked before anything is restored. So is MXCSR,
except in the compacted layout without the quirk `compactedMxcsrFirst`. The reserved words of the
header may be loaded before its first two words or after MXCSR. -/
def execXrstor (op : RestoreOp) (pointers : Size32Up) (a : Address) : Sem Unit := do
  let enabled ← enabledComponents (op == .xrstors) a
  let requested ← requestedComponents enabled
  let doubt := areaDoubt (op == .xrstors)
  probeArea doubt a .read headerEnd 8 [0, headerStart] [headerStart + 8]
  let ahead := if op == .xrstors then doubt else .loadsReorder
  let xfdFirst ← showsIf .xfdCheckedFirst ((← regs).xfd != 0#64)
  let (reserved, words) ← parUnder .loadsReorder (loadAhead ahead (headerWord a) (List.range' 2 6))
    (par (headerWord a 0) (if xfdFirst then headerWord a 1 else formatWord doubt enabled a))
  let header : Bits 512 := words.1 ||| words.2
  let loaded := requested &&& xstateBv header
  when xfdFirst (checkXfd loaded)
  let view ← areaView pointers (XsaveFormat.ofBits (xcompBv header))
  let size := view.extent requested
  let compacted := namesCompacted header
  let present := if compacted then xcompBv header else enabled
  let read := if compacted then loaded else requested
  probeArea doubt a .read size 1 [] [size - 1, firstUsed (requested &&& present) view.format]
  let whole :=
    compacted || (← shows .headerTailChecked) || (← usually doubt (← quirk .headerReadWhole))
  let check := parAll ((reserved.take (if whole then 6 else 1)).map fun x => do
    let word ← loadLate (← orLoad (headerWord a) x) (headerWord a x.1)
    checkHeader op enabled (header ||| word) view.format)
  let moved := movesMxcsr compacted read
  let load := fun (_ : Nat) => (XsaveField.mxcsr view.cpu).load a
  let kept ← parUnder .loadsReorder check (loadAhead .loadsReorder load (if moved then [0] else []))
  let mxcsr := orLoad load (kept.2.headD (0, none))
  probeArea doubt a .read size 1 [view.extent read - 1] []
  checkXfd loaded
  let early := !compacted || (← quirk .compactedMxcsrFirst)
  let late := if op == .xrstors then doubt else .mxcsrCheckFree
  when (← usuallyIf late early moved) (void mxcsr)
  let ks := XsaveComponent.among requested
  let sources := ks.flatMap fun k => (k.fields view).map fun c =>
    (c, if moved && c.offset == mxcsrStart then mxcsr else k.source a (header.bit k.number) c)
  restoreFields (ks.contains .tiledata) (pure ()) (sources ++ (view.looseFields ks).map (·, mxcsr))
  noteRestore view a requested loaded

/-- Register 1 reads as the components in use, counting MXCSR as the compacted layout does. -/
def execXgetbv (index : Bits 32) : Sem (Bits 64) := do
  let r ← regs
  let c ← cpu
  let enabled := r.xcr0.toBits
  if index == 0#32 then pure enabled else do
    gpIf (index != 1#32 || !c.has .xgetbvInUse)
    pure (XsaveComponent.toBits
      (← inUse ⟨c, r.mode, .b64, .compacted enabled⟩ (XsaveComponent.among enabled)))

/-- Clear all but the low `n` bits of the registers that VEX can name. -/
def vzero (n : Nat) : Sem Unit := do
  Sem.forM (keepLowBits n) ((List.range (← regs).mode.lowVectors).map (Bits.ofNat 5))

/-- Upper halves that are enabled again may have been cleared meanwhile. APM 4 1.2.2. -/
def setXcr0 (x : Xcr0) : Sem Unit := do
  let enables := x.zmmHi256 && !(← regs).xcr0.zmmHi256
  modifyRegs fun r => { r with xcr0 := x }
  when (enables && (← quirk .disabledHalfCleared))
    (Sem.forM (fun i => maybe (keepLowBits 256 (Bits.ofNat 5 i))) (List.range 16))

def StateInstr.run : StateInstr → Sem Unit
  | .ldmxcsr src | .vldmxcsr src => do modifyRegs (← parseMxcsr (← readMem .b32 src))
  | .stmxcsr dst | .vstmxcsr dst => do store (← locateMem dst 4 .write) (← regs).mxcsr.toBits
  | .vzeroupper => vzero 128
  | .vzeroall => vzero 0
  | .emms => modifyRegs fun r => { r with x87 := r.x87.withShortTags 0#8 }
  | .fxsave pointers dst => do
    let fields ← legacyFields pointers dst
    touchLegacy dst .write
    writeArea .accessesReorder dst (← fieldWrites (← savedRegs) fields)
  | .fxrstor pointers src => execFxrstor pointers src
  | .xsave op pointers dst => execXsave op pointers dst
  | .xrstor op pointers src => execXrstor op pointers src
  | .xgetbv => do writeEdxEax (← execXgetbv (← readGpr .b32 .rcx))
  | .xsetbv => do
    requireCpl0
    let v ← readEdxEax
    gpIf ((← readGpr .b32 .rcx) != 0#32 || !Bits.subsetOf v (← cpu).reportedComponents)
    stuckUnless (Bits.subsetOf v (← cpu).userComponents)
    let x ← orStuck (Xcr0.ofBits v)
    gpIf (!x.consistent)
    setXcr0 x

end Insn
end X86

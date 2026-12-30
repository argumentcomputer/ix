-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ShadowFrame
public import X86.Sem.Fault
public import X86.Syntax.System
public import X86.Insn.ReadWrite

/-! Managing the shadow stack. To switch stacks, RSTORSSP takes a token from the new stack and
SAVEPREVSSP leaves one on the old. In a token, bit 0 marks 64-bit mode, and bit 1 marks the token
that RSTORSSP leaves for SAVEPREVSSP. SDM 1 18.2.5, APM 2 18.10. -/

@[expose] public section
namespace X86.Insn
open Sem

def requireShadowStack : Sem Unit := do udIf (!(← regs).shadowActive)

/-- SDM 2B RDSSP does not exclude the 8086 modes. -/
def readsShadow : Sem Bool := do
  let r ← regs
  if r.shadowEnabled && r.in8086Mode then shows .rdsspIn8086Mode else pure r.shadowActive

def requireSupervisorShadowStack : Sem Unit := do
  let r ← regs
  udIf (r.cr4.fred || !{ r with cpl := ring0 }.shadowActive)
  requireCpl0

/-- AMD may raise #GP, even for SS, if the segment cannot be written or has a system type.
A writable one that a host left absent is not modelled. `spareBits` has the present bit (7) and the
write bit (1) only for system and unusable segments. -/
def checkOperandSegment (seg : Seg) : Sem Unit := do
  let r ← regs
  let s := r.segment seg
  when (!r.in64BitMode && (← quirk .narrowCetDiffers)) do
    let system := s.spareBits.bit 7
    let absentWritable := !s.readable && s.spareBits.bit 1
    mayGpIf (!s.writable || system)
    when absentWritable (maybe (stuck .system))

/-- Alignment is checked first under `first`, else after the first byte or the whole operand. A tag
may be dropped, kept or refused. -/
def alignedAddress (first : Choice) (a : Address) (bytes : Nat) : Sem (Bits 64) := do
  checkOperandSegment a.seg
  let whole ← linearStart a
  when (whole.toNat % bytes != 0) do
    whenShown first gp
    void (linearAddress a.seg (← effectiveAddress a) 1 .shadowWrite)
    maybe gp
  let la ← linearAddress a.seg (← effectiveAddress a) bytes .shadowWrite
  when (whole != la) (maybe (raise (Segmentation.fault a.seg)))
  gpIf (la.toNat % bytes != 0)
  if whole == la then pure la else anyOf la [whole]

/-- Where the token that restores `ssp` is kept. -/
def tokenSlot (ssp : Bits 64) : Bits 64 := (ssp &&& ~~~7#64) - 8#64

def restoreToken (r : Regs) (ssp : Bits 64) : Bits 64 := ssp.splice 0 (Bits.ofBool 2 r.in64BitMode)

def previousToken (r : Regs) : Bits 64 := (restoreToken r r.ssp).setBit 1 true

/-- CF reports four bytes of padding, which 64-bit code never has. -/
def popPadding : Sem Unit := do
  let r ← regs
  when r.flags.cf do
    gpIf r.in64BitMode
    gpIf ((← loadShadow 32 r.ssp) != 0#32)
    addSsp 4#64

/-- Only APM 3 SAVEPREVSSP checks the mode bit. -/
def checkPrevious (token : Bits 64) : Sem Unit := do
  let r ← regs
  gpIf (!token.bit 1 || r.addressWidth.wrap token != token)
  gpIf (← showsIf .saveprevsspChecksMode (token.bit 0 != r.in64BitMode))

def execClrssbsy (token : Address) : Sem Unit := do
  let valid ← markToken (← alignedAddress .clrssbsyAlignedFirst token 8) false
  setOnlyFlag .cf (!valid)
  unlessShownIf .clrssbsyKeepsStack (!valid) (setSsp 0#64)

def CetInstr.run : CetInstr → Sem Unit
  | .endbr32 => do when (!(← regs).in64BitMode) (setTracker .idle)
  | .endbr64 => do when (← regs).in64BitMode (setTracker .idle)
  | .rdssp size dst => do
    when (← readsShadow) (writeGpr size.size dst (Bits.zext size.bits (← regs).ssp))
  | .incssp size count => do
    requireShadowStack
    let ssp := (← regs).ssp
    let distance := (← readGpr .b8 count).toNat * size.bytes
    let last := ssp + Bits.ofNat 64 (distance - size.bytes)
    void (inTurn .shadowOrderFree (loadShadow size.bits ssp) (loadShadow size.bits last))
    addSsp (Bits.ofNat 64 distance)
  | .rstorssp token => do
    requireShadowStack
    let la ← alignedAddress .rstorsspAlignedFirst token 8
    let r ← regs
    let previous := previousToken r
    let valid := fun t => r.addressWidth.wrap t == restoreToken r t && tokenSlot t == la
    let old ← lockedRmw (← locateShadow la 8 .shadowWrite) fun t => if valid t then previous else t
    raiseIf (!valid old) (.controlProtection .rstorssp)
    setSsp la
    setOnlyFlag .cf (old.bit 2)
  | .saveprevssp => do
    requireShadowStack
    let r ← regs
    gpIf (r.ssp.toNat % 8 != 0)
    addSsp 8#64
    readingAhead [scratch popPadding] do
      let token ← loadShadow 64 r.ssp
      popPadding
      checkPrevious token
      storeShadow (token.splice 0 0#2 - 4#64) 0#32
      storeShadow (tokenSlot token) (restoreToken r token)
  | .wrss size dst src => do
    requireShadowStack
    udIf (!(← regs).cetControl.wrShStkEn)
    storeShadow (← alignedAddress .wrssAlignedFirst dst size.bytes) (← readGpr size.size src)
  | .wruss size dst src => do
    udIn8086Mode
    udIf (!(← regs).cr4.cet)
    requireCpl0
    withRegs { ← regs with cpl := ring3 } do
      let la ← alignedAddress .wrussAlignedFirst dst size.bytes
      storeShadow la (← readGpr size.size src)
  | .setssbsy => do
    requireSupervisorShadowStack
    let ssp ← mayNarrow ((← regs).cet.plSsp.get ring0)
    gpIf (ssp.toNat % 8 != 0)
    takeToken ssp false (.controlProtection .setssbsy)
  | .clrssbsy token => do
    requireSupervisorShadowStack
    execClrssbsy token

end X86.Insn

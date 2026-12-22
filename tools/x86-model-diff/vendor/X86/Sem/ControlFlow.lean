-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access

/-! What calls, returns and indirect jumps do when control-flow enforcement is on. -/

@[expose] public section
namespace X86.Sem

def setTracker (t : Tracker) : Sem Unit := do when (← regs).tracking (modifyRegs (·.withTracker t))

def waitUnlessSuppressed : Sem Unit := do
  when ((← regs).cetControl.tracker != .suppressed) (setTracker .waiting)

/-- Whether the legacy map marks the page of this instruction. SDM 1 18.3.6. -/
def onLegacyPage : Sem Bool := do
  let r ← startRegs
  let page := Bits.field (Segmentation.instructionStart r) 12 (r.cr4.linearBits - 12)
  let width := r.systemWidth
  let la := width.wrap ((r.cetControl.legacyMap ++ 0#12) + Bits.ofNat 64 (page / 8))
  let explicit := Privilege.supervisor r.systemFlags.ac
  let kernel := if ← shows .legacyMapIgnoresAc then .implicit else explicit
  let privilege := if r.inUserMode then .user else kernel
  let loc ← locateLinear r la 1 ⟨.read, privilege, width⟩ gp
  pure ((← load 8 loc).bit (page % 8))

/-- For an instruction that is not ENDBR. On a legacy page the wait ends and the instruction
restarts, so its first and last byte may be fetched again. -/
def checkEndbranch : Sem Unit := do
  let r ← startRegs
  when r.awaitsEndbranch do
    let admitted ← if r.cetControl.legIwEn then onLegacyPage else pure false
    raiseIf (!admitted) (.controlProtection .endbranch)
    persist (·.withTracker (if r.cetControl.suppressDis then .idle else .suppressed))
    Sem.forM (fun rip => maybe (checkFetch rip)) [r.rip, r.addressWidth.wrap ((← regs).rip - 1#64)]

/-- CR4.LASS reads the AC flag, which a transfer may change before or after this access. -/
def locateShadow (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
  let r ← regs
  let everSet := r.systemFlags.ac || (← startRegs).systemFlags.ac
  let ac ← anyBoolIf (r.cr4.lass && everSet)
  let privilege := if r.inUserMode then Privilege.user else .supervisor ac
  whenShownIf .shadowAlignmentChecked (checksAlignment r && la.toNat % size != 0) do
    whenShownIf .endBeforeAlignment (!Segmentation.canonicalRange r la size) (maybe gp)
    alignmentFault
  locateLinear r (r.addressWidth.wrap la) size ⟨kind, privilege, r.addressWidth⟩ gp

def loadShadow (n : Nat) (la : Bits 64) : Sem (Bits n) := do
  load n (← locateShadow la (n / 8) .shadowRead)

def storeShadow {n : Nat} (la : Bits 64) (v : Bits n) : Sem Unit := do
  store (← locateShadow la (n / 8) .shadowWrite) v

def setSsp (ssp : Bits 64) : Sem Unit := modifyRegs fun r => { r with ssp := ssp }

/-- Where no check catches a pointer that is too high, its upper half stays or is cleared. -/
def mayNarrow (ssp : Bits 64) : Sem (Bits 64) := do
  let low := (← regs).addressWidth.wrap ssp
  if low == ssp then pure ssp else anyOf ssp [low]

def narrowSsp : Sem Unit := do
  let r ← regs
  when r.shadowActive do setSsp (← mayNarrow r.ssp)

def addSsp (delta : Bits 64) : Sem Unit := do
  modifyRegs fun r =>
    { r with ssp := r.ssp.splice 0 (Bits.zext r.addressWidth.size.bits (r.ssp + delta)) }
  narrowSsp

end X86.Sem

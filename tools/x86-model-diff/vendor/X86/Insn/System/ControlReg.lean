-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.PageRoot
public import X86.Insn.General.FlagChange
public import X86.Sem.Fault
public import X86.Msr.Masks

/-! MOV to and from control registers. Under `controlsKeepTlb` and `keysKeepTlb` only invalidations
that both manuals promise are made. SDM 3A 5.10.4.1, APM 2 5.5.3. -/

@[expose] public section
namespace X86
open Sem

/-- Bits above 10 exist only with a feature. -/
def Cr4.optional : List (Nat × Feature) :=
  [(11, .umip), (12, .la57), (13, .vmx), (14, .smx), (16, .fsgsbase), (17, .pcid), (18, .xsave),
   (19, .keyLocker), (20, .smep), (21, .smap), (22, .pku), (23, .cetSs), (23, .cetIbt),
   (24, .pks), (25, .uintr), (27, .lass), (28, .lam), (32, .fred)]

def Cr4.implemented (c : CpuModel) : Bits 64 :=
  0x7FF#64 ||| Bits.ofFlags 64 ((Cr4.optional.filter (c.has ·.2)).map fun x => (x.1, true))

namespace Insn.ControlReg

def number : ControlReg → Nat
  | .cr0 => 0
  | .cr2 => 2
  | .cr3 => 3
  | .cr4 => 4
  | .cr8 => 8

def read (r : Regs) : ControlReg → Bits 64
  | .cr0 => r.cr0.toBits
  | .cr2 => r.cr2
  | .cr3 => r.cr3.toBits
  | .cr4 => r.cr4.toBits
  | .cr8 => Bits.zext 64 r.cr8

/-- What MOV reads. The value that CR8 had before INIT is not tracked. -/
def shown : ControlReg → Sem (Bits 64)
  | .cr8 => do
    let kept ← if ← shows .initKeepsCr8 then do pure (← ask .readApic).priorityReset
      else pure false
    if kept then anyWithin 15#64 else do pure (read (← regs) .cr8)
  | cr => do return cr.read (← regs)

def loadPdptes (r : Paging) : Sem (List PageEntry) := do
  checkShortRoot r
  let top ← pdptes r
  let bad ← badPdptes r top
  gpIf (bad.any (·.present) && !(← quirk .pdptesOnDemand))
  gpIf (← showsIf .pdptesRefused (!bad.isEmpty))
  keepPdptes top
  pure top

/-- Before a new root or paging mode takes effect. -/
def checkPdptes (r : Paging) : Sem Unit := do
  when r.usesPae (fence .drain)
  void (loadPdptes r)

def mayCheckPdptes (r : Paging) : Sem Unit := do
  when (← showsBare .writeProtectLoadsPdptes) (checkPdptes r)

/-- Old walks of the context being entered go before the walker can use them. -/
def reloadAfter (change : Regs → Regs) (v : TlbOp) : Sem Unit := do
  fence .drain
  ask (.changeTlb v)
  persist change
  dropPdptes
  changeTlbAfter change v

/-- Code that switches paging must have equal linear and physical addresses. If the host's tables
refuse the next address within this page, the next fetch exits instead. -/
def requireIdentity : Sem Unit := do
  let r ← regs
  let la := Segmentation.instructionStart r
  let same : Sem Bool := do
    let found ← translateLinear la .execute
    pure (found == (← hostAddress la.toNat .execute))
  stuckUnless (← onFault same fun e => pure (e.isNestedPageFault && la.toNat % pageBytes != 0))

/-- With EFER.LME set this enters long mode (SDM 3A 12.8.5, APM 2 14.6). Walks cached before an
INIT, which clears EFER.NXE, may remain, and so may those of a guest. -/
def enablePaging (x : Cr0) : Sem Unit := do
  let r ← regs
  let change := fun (s : Regs) => { s with cr0 := x, efer.lma := s.efer.lme }
  gpIf (r.efer.lme && (!r.cr4.pae || r.cs.codeSize == .code64 || r.cs.codeSize == .reserved))
  gpIf (r.efer.lme && r.tr.size == .b16 && (← quirk .longModeChecksTask))
  checkPdptes (change r).paging
  when (!r.virt.inGuest && !(← showsBare .keysKeepTlb)) (ask (.changeTlb .dropAll))
  changeTlbAfter change .newControls
  whenShown .pagingSwitchNeedsIdentity requireIdentity
  when r.efer.lme (usuallyKeepUpperHalves .legacyUpperHalvesLost)

/-- General and vector register `n`, as far as they exist; R16 to R31 only if XCR0 enables them. -/
def forgetRegisters (n : Nat) : Sem Unit := do
  let c ← cpu
  let narrow := if 16 ≤ᵇ n then 0 else if c.has .avx then 256 else 128
  let v ← anyBits (if c.has .avx512f then 512 else narrow)
  when (n <ᵇ 16 || (← regs).xcr0.apx) do setGpr (.ofNumber n) (← anyBits 64)
  modifyRegs fun r => { r with vec := r.vec.set (Bits.ofNat 5 n) (Bits.zext 512 v) }

/-- Long mode ends with paging. APM 2 14.7 does not say what this does in 64-bit code. -/
def disablePaging (x : Cr0) : Sem Unit := do
  let r ← startRegs
  gpIf (r.in64BitMode && (← quirk .pagingModeLocked))
  stuckIf r.in64BitMode
  whenShown .pagingSwitchNeedsIdentity requireIdentity
  whenShownIf .pagingOffLosesRegisters r.efer.lma (Sem.forM forgetRegisters (List.range' 8 24))
  changeTlbAfter (fun s => { s with cr0 := x, efer.lma := false }) .dropAll

/-- The value a write leaves. On AMD it usually keeps unused bits. -/
def storedCr0 (v : Bits 64) : Sem Cr0 := do
  let x := Cr0.ofBits v
  let unused := if ← quirk .unusedControlBitsLoose then v &&& Cr0.unused else 0#64
  if ← showsIf .cr0DropsUnused (unused != 0#64) then do
    maybe gp
    pure { x with spare := ← anyWithin unused }
  else pure { x with spare := unused }

def switchPaging (old x : Cr0) : Sem Unit :=
  if x.pg == old.pg then serialize else if x.pg then enablePaging x else disablePaging x

/-- Running with caches disabled is not modelled. -/
def writeCr0 (v : Bits 64) : Sem Unit := do
  gpIf (v >>> 32 != 0#64)
  let x ← storedCr0 v
  let r ← regs
  gpIf ((x.pg && !x.pe) || (x.nw && !x.cd) || (!x.pg && r.cr4.pcide) || (!x.wp && r.cr4.cet))
  when (r.paging.usesPae && x.pg && x.wp != r.cr0.wp) (mayCheckPdptes r.paging)
  modifyRegs fun s => { s with cr0 := x }
  switchPaging r.cr0 x
  stuckIf x.cd

/-- Without context identifiers some low bits are unused. -/
def keptLow (x : Cr3) : Sem (Bits 12) := do
  let used := x.low &&& usedRootBits (← regs).paging
  if ← showsIf .cr3DropsUnused (x.low != used) then do
    mayGpIf (← quirk .unusedControlBitsLoose)
    pure used
  else pure x.low

/-- With context identifiers on, the top bit asks to keep cached translations. -/
def writeCr3 (v : Bits 64) : Sem Unit := do
  let c ← cpu
  let r ← regs
  let pcide := r.cr4.pcide
  let keep := pcide && v.msb
  let x := Cr3.ofBits v
  let address := v &&& ~~~Bits.ofFlags 64 [(61, c.has .lam), (62, c.has .lam), (63, pcide)]
  let tooHigh := address >>> c.physBits != 0#64
  gpIf (address >>> 52 != 0#64 || (tooHigh && !c.hasQuirk .unusedControlBitsLoose))
  mayGpIf tooHigh
  let low ← if pcide then pure x.low else keptLow x
  let change := fun (s : Regs) => { s with cr3 := { x with low := low } }
  let reload := reloadAfter change
    (if keep then .dropFailedWalks else .invpcidContext (if pcide then low else 0#12))
  if ← showsIf .pdptesPassStores r.paging.usesPae then do
    let top ← loadPdptes (change r).paging
    reload
    ask (.changeTlb (.addPdptes top))
  else do
    checkPdptes (change r).paging
    reload

def writeCr4 (v : Bits 64) : Sem Unit := do
  let r ← regs
  gpIf (!Bits.subsetOf v (Cr4.implemented (← cpu)))
  mayGpIf (!Bits.subsetOf v (Cr4.implemented (← cpu).asReported))
  let x := Cr4.ofBits v
  gpIf (if r.efer.lma then !x.pae else x.pcide)
  gpIf ((x.cet && !r.cr0.wp) || (x.pcide && !r.cr4.pcide && r.cr3.low != 0#12))
  stuckIf (← showsIf .la57Changes (r.efer.lma && x.la57 != r.cr4.la57))
  gpIf (r.efer.lma && x.la57 != r.cr4.la57)
  stuckUnless (!x.fred || (← quirk .fredDocumented))
  when ([Cr4.pae, Cr4.pge, Cr4.pse, Cr4.smep].any fun bit => bit x != bit r.cr4)
    (checkPdptes { r.paging with cr4 := x })
  when (r.paging.usesPae && x.cet != r.cr4.cet) (mayCheckPdptes { r.paging with cr4 := x })
  let change := fun (s : Regs) => { s with cr4 := x }
  let flush := x.pge != r.cr4.pge || x.pae != r.cr4.pae || (r.cr4.pcide && !x.pcide)
  let kept ←
    if x.pse != r.cr4.pse || (x.smep && !r.cr4.smep) then showsBare .controlsKeepTlb
    else if x.pke && !r.cr4.pke then showsBare .keysKeepTlb
    else pure true
  let drop := if kept && !flush then TlbOp.dropFailedWalks else .dropAll
  let reloads := x.pse != r.cr4.pse || (x.smep != r.cr4.smep && !(← quirk .pdptesOnDemand))
  if flush || reloads then reloadAfter change drop else changeTlbAfter change drop

def write (v : Bits 64) : ControlReg → Sem Unit
  | .cr0 => writeCr0 v
  | .cr2 => do
    modifyRegs fun r => { r with cr2 := v }
    serialize
  | .cr3 => writeCr3 v
  | .cr4 => writeCr4 v
  | .cr8 => do
    gpIf (v >>> 4 != 0#64)
    -- On AMD a write of the value that CR8 shows may change nothing, against APM 2 16.6.4.
    let a ← ask .readApic
    let same := (← quirk .amdApic) && v.slice 0 4 == (← regs).cr8
    let low ← anyOf 0#4 (if same then [a.subPriority] else [])
    let update := setTpr (v.slice 0 4 ++ low)
    if ← showsIf .initKeepsCr8 (a.priorityReset && !same) then maybe update else update
    unlessShown .cr8WriteKeepsBuffer serialize
    writeApic fun b => { b with priorityMoved := true }

def clobberFlags (moved : Gpr) : Sem Unit := do
  let old ← startRegs
  let r ← regs
  let same := r.cr0.toBits == old.cr0.toBits && r.cr4.toBits == old.cr4.toBits
  let u := if same then ChipResult.controlMove else .modeChange
  whenQuirk .controlMoveClobbersFlags (undefinedFlags u [← gpr moved]).write

end Insn.ControlReg
end X86

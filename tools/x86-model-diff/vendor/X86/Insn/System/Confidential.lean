-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.ReadWrite
public import X86.Syntax.System

/-! Enclaves, trusted launch, memory encryption and wrapped keys. No modelled state has an enclave,
an encrypted guest or memory under a programmed key. -/

@[expose] public section
namespace X86.Insn
open Sem

def udUnlessCpl0 : Sem Unit := do udIf ((← regs).cpl != ring0)

def blockAt (g : Gpr) (alignment : Nat) : Sem Address := do
  let a : Address := .inReg .ds g (if (← regs).in64BitMode then .b64 else .b32)
  requireAligned a alignment
  pure a

def requireEnclaves : Sem Unit := do
  gpIf (!(← regs).cr0.pg)
  gpIf (!(← PlatformMsr.setting IntelMsr.featureControl).any IntelMsr.enablesEnclaves)

def requireSmx : Sem Unit := do udIf (!(← regs).cr4.smxe)

def execEncls : Sem Unit := do
  udIn8086Mode
  udUnlessCpl0
  requireEnclaves
  stuck .system

def eenter : Bits 32 := 2#32
def eresume : Bits 32 := 3#32

/-- Outside an enclave only these two functions are allowed. They fault if RBX points to RAM;
enclave memory is not RAM, so reaching it is stuck. -/
def execEnclu : Sem Unit := do
  let r ← regs
  udIn8086Mode
  nmIf r.cr0.ts
  udIf (!r.inUserMode)
  gpIf (![eenter, eresume].contains (← readGpr .b32 .rax))
  gpIf (!r.cr0.ne || r.cs.codeSize == .code16)
  requireEnclaves
  mayGpIf (!r.in64BitMode)
  let thread ← blockAt .rbx pageBytes
  let kind ← anyOf AccessKind.read [.write]
  void (locateMem thread 1 kind)
  let la ← linearPart thread 0 1 kind
  raise (.pageFault la (← programAccess kind) (← anyOf .notEnclave [.permissions]))

/-- Functions 0 and 6 report what the platform supports. The others are for the kernel. -/
def execGetsec : Sem Unit := do
  requireSmx
  let function ← readGpr .b32 .rax
  let report := fun (g : Gpr) => do setGpr g (← anyBits 64)
  when (function != 0#32) (maybe ud)
  if function == 0#32 then report .rax
  else if function == 6#32 then Sem.forM report [.rax, .rbx, .rcx]
  else do
    requireCpl0
    stuck .system

/-- Invalid until bit 24 enables the table of page owners, which a hypervisor may hide.
Narrower code faults as user code does. APM 2 3.2.1 and 15.36.2. -/
def refuseSnp : Sem Unit := do
  if (← regs).cpl == ring0 && (← regs).in64BitMode then do
    stuckIf ((← cpu).has .hypervisor)
    stuckIf (← PlatformMsr.isSet AmdMsr.syscfg 24)
  else maybe gp
  ud

/-- RMPADJUST and RMPQUERY need an encrypted guest. -/
def SnpOp.run : SnpOp → Sem Unit
  | .rmpadjust | .rmpquery => udWithoutVm
  | .rmpread | .rmpupdate | .psmash => refuseSnp

/-- Outside an encrypted guest it returns 0, and CF says that the page is unchanged. -/
def execPvalidate (seg : Seg) (addressSize : Size16Up) : Sem Unit := do
  requireCpl0
  let page := Bits.zext 64 (← readGpr addressSize.size .rax) &&& ~~~0xFFF#64
  whenShown .pvalidateChecksPage (void (locate seg page 1 .read))
  setGpr .rax 0#64
  setOnlyFlag .cf true
  setFlags fun f => { f with zf := true, pf := true }

/-- Any byte of a block may be the first to fault. -/
def touchBlock (a : Address) (kind : AccessKind) : Sem Unit := do
  void (locatePart a (← anyBits 8).toNat 1 kind)

def reportStatus (code : Bits 64) : Sem Unit := do
  setGpr .rax code
  setOnlyFlag .zf (code != 0#64)

/-- The keys are not modelled, so any request may be refused or fail. A bad request may give an
unlisted status instead of #GP (Intel erratum ADL077). SDM 2B PCONFIG. -/
def execPconfig : Sem Unit := do
  udUnlessCpl0
  let function ← readGpr .b32 .rax
  gpIf (Bits.ult (if (← regs).in64BitMode then 2#32 else 0#32) function)
  maybe gp
  touchBlock (← blockAt (if function == 2#32 then .rcx else .rbx) 256) .read
  maybe gp
  reportStatus (Bits.zext 64 (← anyBits 3))

def blockField (firstByte bits : Nat) : Bits 2048 :=
  Bits.zext 2048 (Bits.allOnes bits) <<< (8 * firstByte)

/-- The fields that depend on the platform's secret key get any value. SDM 2B Table 4-13. -/
def execPbndkb : Sem Unit := do
  udUnlessCpl0
  let src ← blockAt .rbx 256
  let dst ← blockAt .rcx 256
  gpIf ((← gpr .rbx) == (← gpr .rcx))
  maybe (touchBlock dst .write)
  touchBlock src .read
  let block ← loadAt .bytewise .ds (← gpr .rbx) 2048
  let sealed := blockField 0 128 ||| blockField 24 96 ||| blockField 64 512
  let challenge := blockField 128 256
  let control := blockField 160 1
  gpIf (block &&& ~~~(sealed ||| challenge ||| control) != 0#2048)
  if ← anyBool then reportStatus 1#64 else do
    touchBlock dst .write
    let result := ((← anyBits 2048) &&& sealed) ||| (block &&& control)
    storeAt .bytewise .plain .ds (← gpr .rcx) result
    reportStatus 0#64

def Confidential.run : Confidential → Sem Unit
  | .encls => execEncls
  | .enclu => execEnclu
  | .getsec => execGetsec
  | .pconfig => execPconfig
  | .pbndkb => execPbndkb
  | .tdcall => do
    udIf (!(← cpu).has .hypervisor)
    requireCpl0
    stuck .system
  | .snp op => op.run
  | .pvalidate seg addressSize => execPvalidate seg addressSize
  | .keyLocker _ => do
    udIf (!(← regs).cr4.kl)
    stuck .system

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Field
public import X86.Syntax.Instr

/-! Readers that only a few x87 and system instructions use. -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def stackPos : DecodeM StackPos := do return ⟨← threeBits 0⟩

def x87Opcode : DecodeM (Bits 11) := do return (← head).opcode.zext 3 ++ (← modrm)

def x87Layout : DecodeM X87Layout := do return if (← opSize) == .b16 then .b16 else .b32

/-- Outside 64-bit mode, some AMD processors ignore the top bit of `vvvv` here. -/
def zeroUpper : DecodeM StateInstr := do
  if (← head).vvvv == 8 && !(← in64BitMode) then amdMayIgnore .vzeroupperField .vvvv else pure ()
  pure .vzeroupper

/-- LOCK can stand in for REX.R. APM 3 MOV CRn. -/
def controlNumber : DecodeM Nat := do
  if (← head).lock && (← has .altMovCr8) then do
    consume .lock
    mayRejectUnless .lockedCr8WithRex ((← head).r == 0)
    pure (regOf (← modrm) + 8)
  else regNumber

def controlReg : DecodeM ControlReg := do
  orInvalid (List.lookup (← controlNumber) [(0, .cr0), (2, .cr2), (3, .cr3), (4, .cr4), (8, .cr8)])

def debugReg : DecodeM (Bits 3) := belowEight regNumber

/-- APX 6.49 and 6.71 neither allow nor refuse EVEX.W. -/
def checkMsrImmW : DecodeM Unit := do
  require (!(← head).w || (← head).encoding == .evex)
  mayRejectUnless .msrImmediateW (!(← head).w)

def modeSize : DecodeM Size32Up := do pure (if ← in64BitMode then .b64 else .b32)

end X86.Decode

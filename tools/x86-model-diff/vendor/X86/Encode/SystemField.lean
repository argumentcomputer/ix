-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field
public import X86.Decode.SystemField

/-! Writers that only a few x87 and system instructions use. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def stackPos (i : StackPos) : Operands := inRm (.plain i.depth.toNat)

def x87Opcode (bits : Bits 11) : Operands := { blank with recorded := some bits }

def x87Layout : X87Layout → Operands
  | .b16 => opSize .b16
  | .b32 => opSize .b32

def controlReg : ControlReg → Operands
  | .cr0 => inReg (.plain 0)
  | .cr2 => inReg (.plain 2)
  | .cr3 => inReg (.plain 3)
  | .cr4 => inReg (.plain 4)
  | .cr8 => inReg (.plain 8)

/-- CR8, with LOCK in place of REX.R. -/
def lockedControlReg : ControlReg → Operands
  | .cr8 => { controlReg .cr0 with lock := true, needs := [.holds (.has .altMovCr8)] }
  | _ => impossible

def debugReg (n : Bits 3) : Operands := inReg (.plain n.toNat)

def modeSize : Size32Up → Operands
  | .b32 => needing (.holds .not64)
  | .b64 => needing (.holds .only64)

end X86.Encode

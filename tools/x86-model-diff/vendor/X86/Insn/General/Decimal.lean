-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Correcting a binary result to decimal digits. -/

@[expose] public section
namespace X86.Insn
open Sem

def lowDigitCarries : Sem Bool := do
  pure (9 <ᵇ Bits.field (← gpr .rax) 0 4 || (← regs).flags.af)

def Adjusted.carries : Adjusted → Sem Bool
  | .sum => lowDigitCarries
  | .difference => do
    let low ← lowDigitCarries
    pure (low || (← showsIf .aasTestsByte (!low && 9 <ᵇ Bits.field (← gpr .rax) 0 8)))

/-- AX after AAA or AAS, before the upper digit of AL is cleared. -/
def Adjusted.digits (result : Adjusted) (carry : Bool) : Sem (Bits 16) := do
  let x := result.apply (← readGpr .b16 .rax) (if carry then 0x106#16 else 0#16)
  let apart := x.splice 8 (result.apply (← readReg (.high .ah)) (Bits.ofBool 8 carry))
  pure (if ← showsIf .digitsApart (apart != x) then apart else x)

/-- The flags follow the low digit. -/
def setDigits (u : ChipResult) (base high low : Bits 8) : Sem Unit := do
  let old ← readGpr .b16 .rax
  writeGpr .b16 .rax (high ++ low)
  setFlags (resultFlags low)
  undefine u [old, Bits.zext 16 base] [.cf, .af, .of]

end X86.Insn

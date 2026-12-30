-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Access

/-! What RDMSR and WRMSR need to know about one register. -/

@[expose] public section
namespace X86.Insn
open Sem

structure MsrSpec where
  implemented : CpuModel → Bool
  read : Regs → Sem (Bits 64)
  write : Bits 64 → Sem Unit
  /-- True of the numbers from 800H to 8FFH. SDM 3A 13.12.2, APM 2 16.11. -/
  needsX2Mode : Bool
  /-- What WRMSR adds to WRMSRNS. -/
  afterWrite : Sem Unit

def MsrSpec.serializing (implemented : CpuModel → Bool) (read : Regs → Sem (Bits 64))
    (write : Bits 64 → Sem Unit) : MsrSpec :=
  ⟨implemented, read, write, false, serialize⟩

end X86.Insn

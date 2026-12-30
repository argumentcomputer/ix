-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove

/-! Moves to and from MMX registers. -/

@[expose] public section
namespace X86.Insn
open Sem

def resetTopFirst : Sem Unit := do
  when ((← quirk .mmxStoreResetsTopFirst) && (← startRegs).x87.status.top != 0#3)
    (unlessShown .mmxFaultKeepsTop (persist resetTop))

/-- Changes to x87 state that outlast a fault of the store. -/
def MmxMove.beforeStore : MmxMove → Sem Unit
  | .movToInt _ (.mem _) _ | .movntq _ _ => resetTopFirst
  | .maskmovq _ _ _ _ => unlessShown .maskmovqFaultKeepsX87 (persist enterMmx)
  | _ => pure ()

def MmxMove.run (instr : MmxMove) : Sem Unit := do
  instr.beforeStore
  match instr with
  | .movFromInt size dst src => do  -- MOVD MOVQ
    writeMmx dst (Bits.zext 64 (← loadForMmx (src.read size.size)))
  | .movToInt size dst src => do  -- MOVD MOVQ
    dst.write size.size (Bits.zext size.bits (← readMmx src))
  | .movq dst src => do writeMmx dst (← readMmx src)
  | .movq2dq dst src => do writeVec .legacy dst (Bits.zext 128 (← readMmx src))
  | .movdq2q dst src => do writeMmx dst (← readVec 64 src)
  | .movntq dst src => do streamTo dst (← readMmx src)
  | .pinsrw dst src index => do
    writeMmx dst (setLaneAt index.toNat (← readMmx dst) (← loadForMmx (src.read .b16)))
  | .pextrw dst src index => do writeGprZx dst (laneAt 16 index.toNat (← readMmx src))
  | .pmovmskb dst src => do setGpr dst (signBits 8 (← readMmx src))
  | .maskmovq seg addressSize src mask => do
    streamSelectedBytes seg addressSize (← readMmx src) (← readMmx mask)

end X86.Insn
